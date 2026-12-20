#!/usr/bin/env python3
"""Group HIGHER integer certificates with the same witness.
For a run, use the lowest c at the right endpoint; require one common
small/large route at both ends. All f-tests on a fixed route are quadratic
concave with c fixed. This is arithmetic discovery/replay, not Lean."""
import hashlib,itertools,json
from pathlib import Path
d={'__name__':'higher'}
p=Path(__file__).parent
exec(compile((p/'higher-pinned.py').read_bytes(),'higher-pinned.py','exec'),d)

def routes(a,b,E,c,cert):
 k,h,p0,t=cert;L=a+b-2;D=c-L;f=E-L;w=a+k-3
 B=b-k
 if (E-t+B-1)//B!=h or not (D>0 and f>0):return 0
 den=L*f*D
 C1=E*E*D
 C=max(C1,E*f*D+c*L*L,L*f*D+f*f*c+L*L*D)
 small=0;large=0
 if k*den<C1:return 0
 if k*den>=C:small|=1
 if f>=L and (b-1)*(k+1)>=E and k*den>=max(C1,(E+L)*f*D+L*L*f):small|=2
 if E<=2*(L-1):large|=1
 if k*den*(b-2*k+2)>=C*(b-k+1):large|=2
 if f>=L and f*D*L-L**3>=w*(f*f-L*L) and k*den*(b-2*k+2)>=C1*(b-k+1):large|=4
 return sum(1<<(3*i+j) for i in range(2) if small>>i&1 for j in range(3) if large>>j&1)

def cmin(a,b,E):
 L=a+b-2
 return max(L+1,(a*b-E-1)*L//(E+1)+1)

def solve(a,b,z,w,cert):
 c=cmin(a,b,w)
 ok=routes(a,b,z,c,cert)&routes(a,b,w,c,cert)
 if ok: yield z,w,c,ok&-ok
 elif z<w:
  m=(z+w)//2
  yield from solve(a,b,z,m,cert)
  yield from solve(a,b,m+1,w,cert)
 else:raise ArithmeticError((a,b,z,cert))

out=[];seen=0;nc=0;np=0;longest=0
for b in range(65,350):
 sha=hashlib.sha256(); cnt=0; groups=0; sing=0; longestB=0
 for a,ys in itertools.groupby(d['formats'](b,b+1),key=lambda q:q[0]):
  z=w=None;cert=None;knt=0
  def emit(z,w,witness):
   return solve(a,b,z,w,witness)
  for _,_,E,lo,hi in ys:
   wnext=d['charged'](a,b,E,lo)
   assert wnext
   cnt+=1
   if z is not None and (E!=w+1 or cert!=wnext):
    for s,t,l,r in emit(z,w,cert):
     sha.update(f'{a}:{s}-{t}@{l}:{r}:{cert}\n'.encode())
     groups+=1;sing+=s==t;longestB=max(longestB,t-s+1)
    z=None
   if z is None: z=E;cert=wnext
   w=E
  if z is not None:
   for s,t,l,r in emit(z,w,cert):
    sha.update(f'{a}:{s}-{t}@{l}:{r}:{cert}\n'.encode())
    groups+=1;sing+=s==t;longestB=max(longestB,t-s+1)
 out.append(dict(b=b,intervals=cnt,groups=groups,singletons=sing,max_run=longestB,sha256=sha.hexdigest()))
 seen+=cnt;nc+=groups;np+=sing;longest=max(longest,longestB)
 if b%50==0: print(b,seen,nc,np,longest,flush=True)
print('ALL',seen,nc,np,longest,flush=True)
(p/'grouped-witnesses-summary-0024.jsonl').write_text(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in out))
