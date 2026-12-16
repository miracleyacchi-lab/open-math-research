#!/usr/bin/env python3
"""C-only accounting for the SHA-pinned Lean receipts.
Invocation:
  python3 -B count.py path/to/Early47Report.log path/to/Early48BatchPilot.lean ...
The source words in each accepted batch, never a sidecar, supply the records.
This is not a substitute for the compiler check or the pointwise Lean theorem.
"""
import re,sys,hashlib,collections
from pathlib import Path
def parse_report(p):
 out={}
 for line in p.read_text().splitlines():
  m=re.fullmatch(r'\((\d+), (\d+), (\d+), (\d+)\)',line)
  if not m:continue
  a,b,k,mask=map(int,m.groups())
  assert mask.bit_count()==k and (a,b) not in out
  out[a,b]=[d for d in range(mask.bit_length()) if mask>>d&1]
 assert set(out)=={(a,b) for a in range(13,25) for b in range(a,65)}
 return {(a,b,d)for (a,b),ds in out.items()for d in ds}
def interval(key):
 a,b,d=key;l=a+b-2;r=a*b-d
 lo=max(2*l-5,b+1,(r-1)*l//(d+1)+1);hi=r*l//d
 assert 13<=a<=24 and a<=b<=64 and l+6<d<=3*b and lo<=hi<(a-1)*(b-1)
 assert (r-1)*l<(d+1)*lo and d*hi<=r*l<d*(hi+1)
 assert (d-l)%(a-2)!=0 and all(x%2 or 2*r%x for x in (a,b))
 return lo,hi,r
def summary(keys):
 t=0
 for k in keys:
  lo,hi,r=interval(k);t+=hi-lo+1
 return len(keys),t
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def signed(p):
 lines=p.with_name('SHA256SUMS').read_text().splitlines()
 assert digest(p)+'  '+p.name in lines
def records(p):
 log=p.with_suffix('.log')
 for z in [p,log]:signed(z)
 lg=log.read_text();src=p.read_text()
 assert 'exit 0 seconds' in lg and 'sorryAx' not in lg and 'error:' not in lg
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
 chunks=re.findall(r'def (k\w+) : List ℕ := \[([^\]]+)\]',src)
 assert chunks
 words=[]
 for tag,lit in chunks:
  assert 'theorem ok'+tag+' : passed '+tag+'=true := by decide +kernel' in src
  words.extend(int(x)for x in lit.split(','))
 return [(x%32,x>>5&127,x>>12&255)for x in words]
def main():
 report=Path(sys.argv[1]);signed(report)
 keys=parse_report(report); print('wing47',*summary(keys))
 found=set()
 for f in sys.argv[2:]:
  p=Path(f);rows=records(p);new=set(rows)
  assert len(rows)==len(new)and not (new&found)and new<=keys
  print(p.name,*summary(new));found.update(new)
 print('verified-union',*summary(found)); print('left',*summary(keys-found))
 for a in range(13,25):
  base={k for k in keys if k[0]==a}
  print(a,*summary(base),*summary(base&found),*summary(base-found))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 main()

