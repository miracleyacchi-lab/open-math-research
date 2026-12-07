#!/usr/bin/env python3
"""Replay pinned literal certificates; retain every attempted rank and actual factors."""
from pathlib import Path
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent.parent / 'continuation_closure_sources'
for name in ('literal.cpp', 'independent.py', 'scan.py', 'disjoint.py', 'uncovered.json', 'small_cases2.txt'):
    shutil.copy2(SOURCE / name, HERE / name)

summary = {'source': str(SOURCE), 'stages': []}
targets = json.loads((HERE / 'uncovered.json').read_text())
inputs = [('literal.log', ''.join(f'{a} {m}\n' for a, m, r in targets)),
          ('small_literal2.log', (HERE / 'small_cases2.txt').read_text())]
for log, data in inputs:
    begin = time.monotonic()
    run = subprocess.run([str(HERE / 'literal')], input=data, text=True, capture_output=True, cwd=HERE)
    (HERE / log).write_text(run.stdout)
    (HERE / (log + '.stderr')).write_text(run.stderr)
    assert run.returncode == 0, (log, run.returncode, run.stderr)
    stage = {'log': log, 'seconds': round(time.monotonic()-begin, 3),
             'exit_code': run.returncode, 'sha256': hashlib.sha256(run.stdout.encode()).hexdigest(),
             'attempts': len(run.stdout.splitlines())}
    summary['stages'].append(stage)
    print(json.dumps(stage), flush=True)

begin = time.monotonic()
with (HERE / 'independent.log').open('w') as out:
    run = subprocess.run([sys.executable, '-u', str(HERE / 'independent.py')], stdout=out, stderr=subprocess.PIPE, text=True, cwd=HERE)
assert run.returncode == 0, run.stderr
actual = (HERE / 'independent.log').read_bytes()
expected = (SOURCE / 'independent.log').read_bytes()
assert actual == expected, 'Independent positive certificates differ from the pinned source log'
summary['stages'].append({'log': 'independent.log', 'seconds': round(time.monotonic()-begin, 3),
                          'exit_code': run.returncode, 'exact_match': True,
                          'sha256': hashlib.sha256(actual).hexdigest()})
print(json.dumps(summary['stages'][-1]), flush=True)

sys.path.insert(0, str(HERE))
import independent
factors = []
for line in actual.decode().splitlines():
    if line.startswith('ALL '):
        continue
    a, m, p, seed, n = map(int, line.split())
    r = (a*m*m + a + 2*m - 3) // (a + 2*m - 2)
    g = independent.gen(seed, p)
    rows = [f'{a} {m} {r} {p}']
    for _ in range(r):
        rows.append(' '.join(str(next(g)) for _ in range(a+2*m)))
    data = ('\n'.join(rows)+'\n').encode()
    name = f'factors_a{a}_m{m}_p{p}_seed{seed}.txt'
    (HERE / name).write_bytes(data)
    factors.append({'a': a, 'm': m, 'r': r, 'p': p, 'seed': seed, 'rank': n,
                    'file': name, 'sha256': hashlib.sha256(data).hexdigest()})
assert len(factors) == 22
summary['factors'] = factors
summary['scope'] = '13 residual finite anchors, 4 additional a=6 seeds, and 5 of the 7 a=8 anchors; prior a=8 widths 33,34 are separate dependencies.'
(HERE / 'results.json').write_text(json.dumps(summary, indent=2)+'\n')
print('ALL_22_PINNED_LITERAL_CERTIFICATES_REPRODUCED_IN_BOTH_IMPLEMENTATIONS', flush=True)
