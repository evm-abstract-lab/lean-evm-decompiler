"""Lock-scoped execution of the repository's original repeated native sampler."""
from pathlib import Path
import datetime,fcntl,hashlib,json,os,subprocess
root=Path('/workspace/scratch/7b0dac3b70f4');repo=root/'lean-evm-decompiler';evidence=root/'evidence'
window=evidence/'matrix-structured-evm64-window.json'
report={'public_candidate':'70f0ee403da5604eb12fb642a3d53eff2d5c4c24','public_baseline':'eb33f5a099f8b61a55e27ced3afa16bd791f1652','events':[],'complete':False,'LEAN_NUM_THREADS':os.environ.get('LEAN_NUM_THREADS')}
def event(name):
 report['events'].append({'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'state':name});window.write_text(json.dumps(report,indent=2)+'\n');print(report['events'][-1],flush=True)
for filename,expected in [('decompile-final-70f0ee4','5f64ab0fc8056d797d6794df4a7072222f1cd57010344982243bff3961330481'),('decompile-baseline-warm-eb33f5a','3e0fda78c4189e0ba7c1271f64aadf3b2872c025d7cd45c18bca52e9137217d3')]:
 assert hashlib.sha256((evidence/filename).read_bytes()).hexdigest()==expected
command=['python','-B','-u','Tests/bench_memory_reading.py','--baseline',str(evidence/'decompile-baseline-warm-eb33f5a'),'--candidate',str(evidence/'decompile-final-70f0ee4'),'--baseline-revision',report['public_baseline'],'--candidate-revision',report['public_candidate'],'--fixtures','Tests/Fixtures/router02.hex','--views','structured','--profiles','evm64','--rounds','2','--save-outputs',str(evidence/'matrix-structured-evm64-outputs'),'--output',str(evidence/'matrix-structured-evm64.json')]
report['command']=command
with Path('/workspace/scratch/980712a41862/lean-heavy.lock').open('rb') as lock:
 event('waiting_for_exclusive_lock');fcntl.flock(lock,fcntl.LOCK_EX);event('exclusive_lock_acquired')
 report['exit_code']=subprocess.run(command,cwd=repo).returncode
 report['complete']=report['exit_code']==0;event('matrix_finished')
 raise SystemExit(report['exit_code'])
