"""Summarize only complete AB/BA groups; retain the interrupted original verbatim."""
from pathlib import Path
import json,hashlib,importlib.util,collections,sys
sys.dont_write_bytecode=True
root=Path('/workspace/scratch/7b0dac3b70f4');e=root/'evidence';repo=root/'lean-evm-decompiler'
initial=json.loads((e/'matrix-initial-interrupted.json').read_text());last=json.loads((e/'matrix-structured-evm64.json').read_text())
assert initial['complete'] is False and len(initial['samples'])==13
assert last['complete'] is True and len(last['samples'])==4
for key in ['binary_sha256','revision_labels','fixture_sha256','platform','logical_cpus']:
 assert initial['metadata'][key]==last['metadata'][key],key
samples=[s for s in initial['samples'] if (s['view'],s['profile'])!=('structured','evm64')]+last['samples']
assert len(samples)==16
expected=[('baseline',0),('candidate',0),('candidate',1),('baseline',1)]
for view in ['source','structured']:
 for profile in ['unrestricted','evm64']:
  group=[s for s in samples if (s['view'],s['profile'])==(view,profile)]
  assert [(s['version'],s['repetition']) for s in group]==expected
  assert len({s['output_sha256'] for s in group})==1
assert initial['samples'][-1]['output_sha256']==last['samples'][0]['output_sha256']
spec=importlib.util.spec_from_file_location('original_sampler',repo/'Tests/bench_memory_reading.py');bench=importlib.util.module_from_spec(spec);spec.loader.exec_module(bench)
metadata=dict(initial['metadata'])
metadata['execution_windows']=[{'file':name,'sha256':hashlib.sha256((e/name).read_bytes()).hexdigest()} for name in ['matrix-initial-interrupted-window.json','matrix-structured-evm64-window.json']]
metadata['sample_selection']='The first three complete AB/BA configurations from the interrupted initial run, plus an entire four-sample rerun of structured/evm64. The initial unpaired structured/evm64 baseline is excluded; both original sampler JSON files remain unchanged.'
metadata['original_reports']=[{'file':name,'sha256':hashlib.sha256((e/name).read_bytes()).hexdigest()} for name in ['matrix-initial-interrupted.json','matrix-structured-evm64.json']]
report={'schema_version':2,'complete':True,'assembly_kind':'completed_configuration_groups','metadata':metadata,'metric_notes':initial['metric_notes'],'samples':samples,'summary':bench.summarize(samples)}
report['comparisons']=bench.compare(report['summary'])
(e/'final-matrix.json').write_text(json.dumps(report,indent=2)+'\n')
for pair in report['comparisons']:
 view,profile=pair['view'],pair['profile'];b,c=[next(s for s in report['summary'] if s['view']==view and s['profile']==profile and s['version']==version) for version in ['baseline','candidate']]
 print(view,profile,'wall',b['median_seconds'],c['median_seconds'],'saved_percent',100*(1-pair['median_seconds_ratio']),'rss_mib',b['median_peak_rss_bytes']/2**20,c['median_peak_rss_bytes']/2**20,'hash',c['output_sha256'])
