"""Restore or verify original replay-parent-style merged Mathlib package root.
The sparse 3-file old/math tree cannot itself precede standard Mathlib in LEAN_PATH.
All sources remain immutable; destination uses relative symlinks if newly created.
"""
from pathlib import Path
import hashlib,os,sys,json
R=Path(os.environ.get('H3_RESTORE_WORKSPACE',str(Path(__file__).resolve().parents[2]))).resolve();B=R/'h3-dot-base-recovery/base';O=B/'old/math-full';M=B/'v/math/.lake/build/lib/lean';P=B/'prev/runtime/objects';H=B/'prev/runtime/math-extra.sha256'
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
expected={str(p.relative_to(M)):p for p in (M/'Mathlib').rglob('*') if p.is_file()}
standard=len(expected);over={}
for line in H.read_text().splitlines():
 h,n=line.split('  ',1);p=P/n;assert sha(p)==h,(n,h)
 assert n not in expected,(n,'would overwrite canonical source');expected[n]=p;over[n]=h
if not O.exists():
 O.mkdir()
 for n,p in sorted(expected.items()):
  d=O/n;d.parent.mkdir(parents=True,exist_ok=True);d.symlink_to(os.path.relpath(p,d.parent))
actual={str(p.relative_to(O)):p for p in O.rglob('*') if p.is_file()}
assert set(actual)==set(expected),(set(actual)-set(expected),set(expected)-set(actual))
for n,p in actual.items():
 assert p.is_symlink() and p.resolve()==expected[n].resolve(),(n,p.resolve(),expected[n].resolve())
for n,h in over.items():assert sha(actual[n])==h
f='Mathlib/Algebra/MvPolynomial/Funext.olean';assert f in actual
pairs={n:hashlib.sha256(str(p.relative_to(R)).encode()).hexdigest() for n,p in expected.items()}
# Custody checks topology; original canonical bytes are fixed by the base Mathlib and override manifests.
out={'schema':'h3-merged-mathlib-overlay-v1','canonical_root':str(M.relative_to(R)),'merged_root':str(O.relative_to(R)),'canonical_files':standard,'archived_extra_files':over,'total_files':len(actual),'funext_size':actual[f].stat().st_size,'funext_sha256':sha(actual[f]),'topology_digest':hashlib.sha256(json.dumps(pairs,sort_keys=True).encode()).hexdigest(),'status':'all symlink paths exactly match canonical files or extra SHA-verified archived files, no file changed'}
print(json.dumps(out,indent=2))
