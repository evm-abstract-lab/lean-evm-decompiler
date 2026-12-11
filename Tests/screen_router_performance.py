#!/usr/bin/env python3
"""One idle-window comparison of frozen native Router candidates.

The supplied checkpoint labels, input and complete outputs are recorded. Every finished process
has its own wait4 CPU/RSS measurements; an interrupted process is never synthesized
from elapsed wall time. Diagnostics exercise the actual production plan.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('reading_bench', ROOT/'Tests/bench_memory_reading.py')
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, report):
    temporary = path.with_suffix('.json.tmp')
    temporary.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
    temporary.replace(path)


def pair(value):
    name, path = value.split('=', 1)
    if not name or not path or '/' in name:
        raise argparse.ArgumentTypeError('expected label=value')
    return name, path


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--variant', action='append', type=pair, required=True)
parser.add_argument('--revision', action='append', type=pair, required=True)
parser.add_argument('--directory', type=Path, required=True)
parser.add_argument('--profile', choices=['evm64','unrestricted'], default='unrestricted')
parser.add_argument('--view', choices=['source','structured'], default='source')
args = parser.parse_args()
variants = [(name, Path(path).resolve()) for name, path in args.variant]
assert len(dict(variants)) == len(variants) and variants[0][0] == 'baseline'
revisions = dict(args.revision)
assert set(revisions) == set(dict(variants))
fixture = ROOT/'Tests/Fixtures/router02.hex'
directory = args.directory.resolve()
directory.mkdir(parents=True, exist_ok=True)
report_path = directory/'report.json'
assert not report_path.exists(), 'use a new directory; completed measurements must not be overwritten'
hashes = {name: sha(binary) for name,binary in variants}
report = {
    'complete': False,
    'started_at_utc': datetime.now(timezone.utc).isoformat(),
    'schema': 'router-performance-screen-v1',
    'checkpoint': revisions['baseline'],
    'script_sha256': sha(Path(__file__)),
    'profile': args.profile, 'view': args.view, 'rounds': 1,
    'binary_sha256': hashes, 'revision_labels': revisions,
    'fixture_sha256': sha(fixture),
    'measurement_scope': 'Fresh native CLI with production memory diagnostics enabled; one sample per variant in a shared idle window.',
    'samples': [], 'in_progress': None,
}
save(report_path, report)
baseline_output = None
baseline_diagnostics = None
try:
    for name,binary in variants:
        output = directory/(name+'.txt')
        errors = directory/(name+'.stderr')
        diagnostics = directory/(name+'.diagnostics.json')
        command = [str(binary), '--reading-context', args.profile]
        command.append("--source-order" if args.view == "source" else "--reading")
        command += ['--memory-diagnostics',str(diagnostics),'--file',str(fixture)]
        report['in_progress'] = {'variant':name,'command':command,'started_at_utc':datetime.now(timezone.utc).isoformat()}
        save(report_path,report)
        print(json.dumps({'started':name,'profile':args.profile,'view':args.view}),flush=True)
        with output.open('wb') as stdout, errors.open('wb') as stderr:
            started = time.perf_counter()
            process = subprocess.Popen(command,cwd=ROOT,stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr)
            try:
                _,status,usage = os.wait4(process.pid,0)
            except BaseException:
                process.kill()
                process.wait()
                raise
            process.returncode = os.waitstatus_to_exitcode(status)
            wall = time.perf_counter()-started
        if process.returncode:
            raise RuntimeError(f'{name} exited {process.returncode}: {errors.read_text()[-4000:]}')
        raw = output.read_bytes()
        data = json.loads(diagnostics.read_text())
        output_hash = hashlib.sha256(raw).hexdigest()
        if baseline_output is None:
            baseline_output = output_hash
            baseline_diagnostics = data
        sample = {
            'variant':name,'command':command,'seconds':wall,
            'user_cpu_seconds':usage.ru_utime,'system_cpu_seconds':usage.ru_stime,
            'peak_rss_bytes':usage.ru_maxrss*(1 if sys.platform=='darwin' else 1024),
            'output_file':str(output),'output_sha256':output_hash,
            'diagnostics_file':str(diagnostics),'diagnostics_sha256':sha(diagnostics),
            'same_complete_output_as_baseline':output_hash==baseline_output,
            'same_complete_diagnostics_as_baseline':data==baseline_diagnostics,
            'metrics':bench.visible_metrics(raw.decode()),
        }
        report['samples'].append(sample)
        report['in_progress'] = None
        save(report_path,report)
        print(json.dumps({k:v for k,v in sample.items() if k!='metrics'}),flush=True)
    assert hashes == {name:sha(binary) for name,binary in variants}, 'binary changed during measurement'
    assert report['fixture_sha256'] == sha(fixture), 'fixture changed during measurement'
    report['complete'] = True
except BaseException as error:
    report['error'] = f'{type(error).__name__}: {error}'
    save(report_path,report)
    raise
save(report_path,report)
