#!/usr/bin/env python3
"""Rebuild verified H3 workstream modules sequentially under Lean's cap."""
import argparse
import hashlib
import sys
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
OK_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PRIOR = ('Coverage', 'GridBase', 'Target', 'Plateau', 'QuotientCore', 'TransportBudget',
         'ProjectedLift', 'ModularLift', 'ProjectedTangent', 'SmallModGrid', 'InterfaceSmoke')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path)
    parser.add_argument('--base', type=Path, default=Path(__file__).resolve().parent.parent/'Lean')
    parser.add_argument('--lowmem', type=Path, default=Path(__file__).resolve().parent.parent/'LeanLowMemory')
    parser.add_argument('--wave2', type=Path, default=Path(__file__).resolve().parent.parent/'LeanWave2')
    parser.add_argument('--wave3', type=Path, default=Path(__file__).resolve().parent.parent/'LeanWave3')
    parser.add_argument('--wave4', type=Path, default=Path(__file__).resolve().parent.parent/'LeanWave4')
    parser.add_argument('--limit-mb', type=int, default=3072)
    parser.add_argument("--lock", type=Path, help="optional flock shared with other Lean checks")
    parser.add_argument("--only", nargs="+", help="verify specific modules and their complete local dependency graph")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    if args.limit_mb < 1:
        parser.error('--limit-mb must be positive')
    rev = subprocess.check_output(['git','rev-parse','HEAD'], cwd=mathlib, text=True).strip()
    version = subprocess.check_output(['lake','env','lean','--version'], cwd=mathlib, text=True).strip()
    if rev != PIN or not version.startswith('Lean (version 4.33.1,'):
        raise SystemExit(f'Incorrect pinned toolchain: {rev}, {version}')
    print(version, flush=True)
    begin = [(args.base.resolve() if k<6 else args.lowmem.resolve())/(n+'.lean') for k,n in enumerate(PRIOR)]
    root = Path(__file__).resolve().parent
    wave2 = args.wave2.resolve()
    generated_tmp = tempfile.TemporaryDirectory(prefix='h3-wave3-src-')
    work = Path(generated_tmp.name)
    generated = work/'wave2'
    subprocess.run([sys.executable, str(wave2/'materialize_binary.py'), str(generated)],
                   check=True, stdout=subprocess.DEVNULL)
    expected = dict(line.split('  ', 1)[::-1] for line in
                    (wave2/'RECONSTRUCTED-SHA256SUMS').read_text().splitlines())
    actual = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in generated.glob('*.lean')}
    if actual != expected:
        raise SystemExit('the reconstructed wave 2 certificate sources did not match')
    wave3 = args.wave3.resolve()
    def materialize(source: Path, dest: Path):
        shutil.copytree(source,dest)
        subprocess.run([sys.executable,'materialize_stage.py'], cwd=dest,check=True,stdout=subprocess.DEVNULL)
        subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=dest,check=True)
        return sorted(dest.glob('*.lean'))
    finite3 = materialize(wave3/'Finite',work/'finite3')
    wave4 = args.wave4.resolve()
    finite4 = materialize(wave4/'Finite',work/'finite4')
    finite5 = work/'finite5'
    shutil.copytree(root/'Finite',finite5)
    subprocess.run([sys.executable,'materialize.py'],cwd=finite5,check=True,stdout=subprocess.DEVNULL)
    subprocess.run([sys.executable,'materialize_stage.py'],cwd=finite5,check=True,stdout=subprocess.DEVNULL)
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=finite5,check=True)
    top79 = finite5/'top-79'
    subprocess.run([sys.executable,'quotient_render.py','7-9-41'],cwd=top79,check=True,stdout=subprocess.DEVNULL)
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=top79,check=True)
    previous = [p for p in wave2.rglob('*.lean') if not p.name.startswith('GF2Data')]
    previous += [p for p in wave3.rglob('*.lean') if 'Finite' not in p.relative_to(wave3).parts]
    previous += [p for p in wave4.rglob('*.lean') if 'Finite' not in p.relative_to(wave4).parts]
    new = [p for p in sorted(root.rglob('*.lean')) if 'Finite' not in p.relative_to(root).parts]
    new += sorted(finite5.glob('*.lean')) + sorted(top79.glob('*.lean'))
    nodes = begin + sorted(previous) + sorted(generated.glob('*.lean')) + finite3 + finite4 + sorted(new)
    print(f'Located {len(new)} wave 5 Lean sources; materialized exact witness data.',flush=True)
    src = {path.stem:path for path in nodes}
    if len(src) != len(nodes):
        raise SystemExit("duplicate module name in combined source graph")
    requirements = {}
    for n,path in src.items():
        text = path.read_text()
        assert not re.search(r'(?m)^\s*(?:(?:private|public)\s+)?(?:axiom|sorry|admit)\b',text), path.name
        requirements[n] = set(re.findall(r'(?m)^import\s+([^\s]+)',text)).intersection(src)
    prior_order = {n:k for k,n in enumerate(PRIOR)}
    def priority(n):
        return (prior_order.get(n,len(PRIOR)), n)
    pending = set()
    wanted = args.only if args.only is not None else [path.stem for path in new]
    pending_work = wanted[:]
    while pending_work:
        n = pending_work.pop()
        if n not in pending:
            pending.add(n)
            pending_work.extend(requirements[n])
    peaks = {}
    audited = 0
    quiet = 0
    with tempfile.TemporaryDirectory(prefix='h3-wave-') as build:
        env = {**os.environ, 'LEAN_PATH': build}
        while pending:
            n = min((v for v in pending if not (requirements[v]&pending)), default=None, key=priority)
            if n is None:
                raise SystemExit('cyclic local module dependencies')
            path = src[n]
            out = Path(build)/(n+'.olean')
            print(f'CHECK {n}',flush=True)
            cmd=['lake','env','lean','-j','1','-M',str(args.limit_mb),'-DwarningAsError=true',
                 f'--root={path.parent}','-o',str(out),str(path)]
            st = time.monotonic()
            if args.lock is not None:
                cmd = ["flock", str(args.lock), *cmd]
            with tempfile.TemporaryFile(mode='w+') as log:
                with subprocess.Popen(cmd, cwd=mathlib, env=env, stdout=log, stderr=log) as p:
                    _, code, memory = os.wait4(p.pid,0)
                    p.returncode = os.waitstatus_to_exitcode(code)
                log.seek(0)
                output = log.read()
            if output:
                print(output.rstrip(), flush=True)
            if p.returncode:
                raise SystemExit(f'{n} failed: {p.returncode}')
            assert 'sorryAx' not in output
            for body in re.findall(r'depends on axioms: \[([^]]*)\]', output):
                ax = set(a.strip() for a in body.split(',') if a.strip())
                if not ax.issubset(OK_AXIOMS):
                    raise SystemExit(f'{n}: unexpected axioms {ax - OK_AXIOMS}')
                audited += 1
            quiet += output.count('does not depend on any axioms')
            peaks[n] = memory.ru_maxrss / 1024
            print(f'PASS {n}: {peaks[n]:.1f} MiB peak RSS; {time.monotonic()-st:.2f}s', flush=True)
            pending.remove(n)
    print(f'PASS {len(peaks)} modules, {audited+quiet} reported axiom audits, max {max(peaks.values()):.1f} MiB peak RSS.')

if __name__ == '__main__':
    main()
