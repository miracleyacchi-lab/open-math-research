"""Check local import closure against saved Lean and kernel records.
Runs no Lean jobs. Optional --objects also matches SHA-256 of cached oleans.
External Lean, Mathlib and upstream checker runs are separate.
"""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('work', type=Path)
parser.add_argument('root')
parser.add_argument('--objects',action='store_true')
args=parser.parse_args()
here=Path(__file__).resolve().parent
checked=json.loads((here/'checked.json').read_text())['modules']
seen={}
errors=[]
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def visit(n):
    if n in seen or n.startswith(('Mathlib','Lean.','Std.')): return
    f=args.work/(n+'.lean')
    src=f.read_text()
    seen[n]=(f.stat().st_size,digest(f))
    row=checked.get(n,{})
    if not row.get('lean') or not row.get('leanchecker'): errors.append(f'{n}: build or replay missing')
    if row.get('source_sha256') != seen[n][1]:errors.append(f'{n}: source mismatch')
    if args.objects and row.get('olean_sha256')!=digest(f.with_suffix('.olean')):
        errors.append(f'{n}: object mismatch')
    if '#print axioms ' in src:
        if 'axiom_log' not in row:errors.append(f'{n}: missing audit')
        else:
            subprocess.run([sys.executable,'-B',str(here.parents[1]/'audit.py'),str(f),str(here/row['axiom_log'])],
                           check=True,stdout=subprocess.DEVNULL)
    for m in re.findall(r'^import ([\w.]+)',src,re.M):visit(m)
visit(args.root)
if errors:raise SystemExit('\n'.join(errors))
print(args.root,len(seen),'matched project modules with kernel records,',
      sum('axiom_log' in checked[m] for m in seen),'axiom logs,',
      'objects matched' if args.objects else 'source check only')
