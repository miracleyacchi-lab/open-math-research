#!/usr/bin/env python3
"""Check H3 modules serially and report observed child peak RSS (Linux)."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import time

MATHLIB_PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
BASE = ('Coverage', 'GridBase', 'Target', 'Plateau', 'QuotientCore', 'TransportBudget')
EXTRA = ('ProjectedLift', 'ModularLift', 'ProjectedTangent', 'SmallModGrid', 'InterfaceSmoke')

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('mathlib', type=Path)
parser.add_argument('--base', type=Path, required=True, help='original six-module Lean directory')
parser.add_argument('--limit-mb', type=int, default=3072, help='Lean allocation guard, not an OS RSS limit')
args = parser.parse_args()
if args.limit_mb < 1:
    parser.error('--limit-mb must be positive')
mathlib = args.mathlib.resolve()
extras = Path(__file__).resolve().parent
base = args.base.resolve()
if subprocess.check_output(['git','rev-parse','HEAD'], cwd=mathlib, text=True).strip() != MATHLIB_PIN:
    raise SystemExit(f'Expected Mathlib {MATHLIB_PIN}')
version = subprocess.check_output(['lake','env','lean','--version'], cwd=mathlib, text=True).strip()
if not version.startswith('Lean (version 4.33.1,'):
    raise SystemExit(f'Expected Lean 4.33.1; got {version}')
print(version, flush=True)
peaks = []
with tempfile.TemporaryDirectory(prefix='h3-sequential-') as tmp:
    env = {**os.environ, 'LEAN_PATH': tmp}
    for root, modules in ((base, BASE), (extras, EXTRA)):
        for module in modules:
            expected = root / (module + '.lean')
            output = Path(tmp) / (module + '.olean')
            command = ['lake','env','lean','-j','1','-M',str(args.limit_mb),'-DwarningAsError=true',
                       f'--root={root}','-o',str(output),str(expected)]
            print(f'CHECK {module} (single worker; allocation guard {args.limit_mb} MB)', flush=True)
            t = time.monotonic()
            with subprocess.Popen(command, cwd=mathlib, env=env) as p:
                _, status, usage = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
                if p.returncode:
                    raise SystemExit(f'{module} failed: exit {p.returncode}')
            peaks.append(usage.ru_maxrss)
            print(f'PASS {module}: peak RSS {usage.ru_maxrss / 1024:.1f} MiB; {time.monotonic()-t:.2f}s', flush=True)
print(f'PASS {len(peaks)} modules; maximum observed peak RSS {max(peaks)/1024:.1f} MiB; not full H3.', flush=True)
