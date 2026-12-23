#!/usr/bin/env python3
"""Bootstrap exact P50 manifests and previous accepted/pending recovery from fixed Git.
No Lean run, no Git write, no existing file overwrite. Run from EMPTY directory.
Later restore_exact.py supplies selected research objects; this does not claim full P50.
"""
from pathlib import Path, PurePosixPath
import hashlib,subprocess,tarfile,io,argparse,concurrent.futures
P='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
REF='3a4d84c75f8e945eac5ae8aceb9b815e18592399'; URL='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+REF+'/'+P
args=argparse.ArgumentParser();args.add_argument('out');args=args.parse_args()
R=Path(args.out);R.mkdir(parents=True,exist_ok=True)
if any(R.iterdir()):raise SystemExit('Use a new empty directory; no overwrite')
D=R/'h3-recovery-1630';D.mkdir();Q=D/'P50';Q.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def get(rel,p):
 p.parent.mkdir(parents=True,exist_ok=True);tmp=p.with_name(p.name+'.tmp')
 subprocess.run(['curl','-fLsS','--retry','2','--max-time','90',URL+rel,'-o',str(tmp)],check=True)
 tmp.rename(p);return p.read_bytes()
def archive(folder,stem,local,extract=None):
 mf=get(folder+'/'+stem+'.parts.sha256',local/(stem+'.parts.sha256'))
 def one(ln):
  h,n=ln.split(maxsplit=1);n=Path(n).name
  b=get(folder+'/'+n,local/n)
  if sha(b)!=h:raise ValueError('part SHA '+n)
  return b
 with concurrent.futures.ThreadPoolExecutor(4) as ex:b=b''.join(ex.map(one,mf.decode().splitlines()))
 if extract is not None:
  with tarfile.open(fileobj=io.BytesIO(b)) as t:
   for m in t:
    n=PurePosixPath(m.name)
    if n.is_absolute() or '..' in n.parts:raise ValueError('unsafe member '+m.name)
    if not m.isfile():continue
    data=t.extractfile(m).read();out=extract/n;out.parent.mkdir(parents=True,exist_ok=True)
    if out.exists() and out.read_bytes()!=data:raise ValueError('existing mismatch '+str(out))
    if not out.exists():out.write_bytes(data)
 print(stem,'archive SHA',sha(b),'bytes',len(b))
archive('Continuation-1140-1223/OfficialReplay/FiveM18','EXACT-CLOSURE-P50-1140',Q,Q/'contents')
for n in ['cache-targets.txt','mathlib-F-extra-targets.txt','restore-standard-1630.sh','guarded_verify.sh','process_metrics.py','STD-LEAN-PATH']:
 get('Continuation-1630-1223/Operations/'+n,D/n)
# The protected old and new records remain at fixed commits and should be retrieved only on demand.
p=Q/'contents/h3-root-1140/FiveM18Fresh/FreshFinal'
assert sha((p/'FiveM18CutP491140.lean').read_bytes())=='eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1'
assert sha((p/'FiveM18CutP491140.olean').read_bytes())=='6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4'
print('P50 standalone source/object exact; research dependency closure remains separate.')
print('After checking package pins, cd',R,'and run bash h3-recovery-1630/restore-standard-1630.sh')
