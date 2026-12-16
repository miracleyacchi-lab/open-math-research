from pathlib import Path as P
import sys,json,re
from math import gcd
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def pack(xs,B):
 return sum(x*B**i for i,x in enumerate(xs))
names=set();seen=[]
swaps=['xyz','yxz','xzy','zxy','yzx','zyx']
prior={tuple(map(int,s.split())) for s in P('prior').read_text().splitlines()}
for row in P(sys.argv[1]).read_text().splitlines():
 dat=json.loads(row)
 if len(dat)==3:continue
 a,b,c,ori,f,q,s,plan=dat
 if (a,b,c) in names:continue
 assert (a,b,c) in prior
 names.add((a,b,c))
 m,n,e=[[a,b,c][i] for i in ['xyz'.index(r) for r in swaps[ori]]]
 rank=(a*b*c+a+b+c-3)//(a+b+c-2)
 M=[(i+1)*rank//m-i*rank//m for i in range(m)]
 D=[M[i]+M[(i+f)%m]-n for i in range(m)]
 assert len(plan)==m
 idx=[]
 masks=[]
 for i,(mask,L,R) in enumerate(plan):
  x=(i+s)%m; p=(x-f)%m; j=(i+q)%m
  K=n-M[x]; E=e-M[x]-M[p]
  assert len(L)==M[j] and len(R)==M[i]
  assert max(L+R)<E and min(L+R)>=0
  assert n<=M[x]+M[p]<=min(rank,e)
  assert 0<=D[i]<M[i] and 0<=mask<2**D[i]
  masks.append(mask)
  for W in (L,R):
   V=[0]*E
   assert len(set(W))==len(W)
   for ix,z in enumerate(W):V[z]=ix
   idx.extend([pack(W,256),pack(V,256)])
 code=pack(masks,2**64)
 tag=f'{a}_{b}_{c}'
 hdr=f'''import MidAllMaskClipArithmetic

namespace RectangularH3.Packet.AllMaskClip
set_option maxHeartbeats 8500000
set_option maxRecDepth 8500

def slots_{tag} : Array Nat := #[
'''
 hdr+='  '+',\n  '.join(', '.join(map(str,idx[i:i+4])) for i in range(0,len(idx),4))+']\n'
 hdr+=f'''theorem valid_{tag} : test {m} {n} {e} {f} {q} {s} {code}
    (fun i => (slots_{tag})[i]?.getD 0) = true := by decide +kernel
#print axioms valid_{tag}
end RectangularH3.Packet.AllMaskClip
'''
 P(f'MidAllMaskClipData{tag}.lean').write_text(hdr)
 seen.append((tag,a,b,c,ori,m,n,e))
print(len(names),*[k[0] for k in seen])
src='import MidAllMaskClipGate\n'
src+=''.join(f'import MidAllMaskClipData{k}\n' for k,*_ in seen)
src+='\nnamespace RectangularH3.Packet.AllMaskClip\n'
proof=['exact h','exact Boundary.Matching.swap_first h','exact Boundary.Matching.swap_last h',
       'exact Boundary.Matching.swap_last (Boundary.Matching.swap_first h)',
       'exact Boundary.Matching.swap_first (Boundary.Matching.swap_last h)',
       'exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (Boundary.Matching.swap_first h))']
for tag,a,b,c,ori,m,n,e in seen:
 src+=f'''
theorem gridclip_{tag} : GridSpan {a} {b} {c} (expected {a} {b} {c}) := by
  have h := grid_rot (by decide) (by decide) valid_{tag}
  {proof[ori]}
#print axioms gridclip_{tag}
'''
src+='end RectangularH3.Packet.AllMaskClip\n'
P('MidAllMaskClipDone.lean').write_text(src)
