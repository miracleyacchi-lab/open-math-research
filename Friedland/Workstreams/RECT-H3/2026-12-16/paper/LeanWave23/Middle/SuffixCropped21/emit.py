from pathlib import Path as P
import json,sys
sys.set_int_max_str_digits(0)
def pack(X,B):
 assert all(0<=x<B for x in X)
 return sum(x*B**i for i,x in enumerate(X))
def pair(o,A):
 return [pack([(i+o)%A for i in range(A)],64),pack([(i-o)%A for i in range(A)],64)]
names=[]
split_keys={tuple(map(int,p.split())) for p in P('split-keys').read_text().splitlines()} if P('split-keys').exists() else set()
prior={tuple(map(int,x.split())) for x in P('prior').read_text().splitlines()}
sym=['xyz','yxz','xzy','zxy','yzx','zyx']
proof=['exact h','exact Boundary.Matching.swap_first h','exact Boundary.Matching.swap_last h',
       'exact Boundary.Matching.swap_last (Boundary.Matching.swap_first h)',
       'exact Boundary.Matching.swap_first (Boundary.Matching.swap_last h)',
       'exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (Boundary.Matching.swap_first h))']
for fn in sys.argv[1:]:
 for line in P(fn).read_text().splitlines():
  data=json.loads(line)
  if len(data)==3: continue
  a,b,c,ori,f,q,s,rows,*extra=data
  key=(a,b,c)
  if key in names:continue
  assert key in prior
  names.append(key)
  tag='%d_%d_%d'%key
  A,B,C=([a,b,c]['xyz'.index(i)] for i in sym[ori])
  R=(a*b*c+a+b+c-3)//(a+b+c-2)
  M=extra[0] if extra else [(i+1)*R//A-i*R//A for i in range(A)]
  assert sum(M)==R and len(M)==A
  D=[M[i]+M[(i+f)%A]-B for i in range(A)]
  masks=[x[0] for x in rows]
  idx=[]
  for i, (_,L,T) in enumerate(rows):
   j=(i+q)%A;g=(i+s)%A;p=(g-f)%A;e=C-M[g]-M[p]
   k=B-M[g]
   assert len({i,j,g,p})==4 and min(k,e)>=0
   assert 0<=D[i]<M[i] and 0<=masks[i]<1<<D[i]
   loads=[0]*e
   credits=0
   for donor,Z,col in ((j,L,0),(i,T,1)):
    offset=M[donor]-len(Z)
    d=D[donor];mask=masks[donor]
    assert 0<=offset<=M[donor]
    assert all(((mask>>ni)&1)!=col for ni in range(min(offset,d)))
    assert len(set(Z))==len(Z) and all(0<=e0<e for e0 in Z)
    V=[0]*e
    for ni,e0 in enumerate(Z):
     h=offset+ni
     ld=sum(((mask>>min(h,jj))&1)==col for jj in range(d))
     V[e0]=ni;loads[e0]+=ld+1
     credits+=ld
    idx.extend([offset,pack(Z,256),pack(V,256)])
   credits-=sum(max(0,x-k) for x in loads)
   assert k*e<=R-M[g]-M[p]+credits
  gate='testFree' if extra else 'test'
  nums = [A,B,C,pack(M,64),*pair(f,A),*pair(q,A),*pair(s,A)] if extra else [A,B,C,f,q,s]
  nums.append(pack(masks,2**64))
  split=bool(extra) and key in split_keys
  imp='MidCropReflect' if split else 'MidCropArithmetic'
  src=f'''import {imp}

namespace RectangularH3.Packet.Crop

set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

def slots_{tag} : Array Nat := #[
'''
  src+='  '+',\n  '.join(', '.join(map(str,idx[i:i+6])) for i in range(0,len(idx),6))+']\n'
  if split:
   args=' '.join(map(str,[nums[i] for i in [0,1,2,3,4,5,6,8,10]]))
   src+=f'\nprivate def check_{tag} := step {args} (fun i => (slots_{tag})[i]?.getD 0)\n'
   for off in range(0,A,3):
    n=min(3,A-off)
    src+=f'private theorem block_{off} : Atlas.every (fun i => check_{tag} ({off}+i)) {n} = true := by decide +kernel\n'
  ending=f'''
theorem valid_{tag} : {gate} {' '.join(map(str,nums))}
    (fun i => (slots_{tag})[i]?.getD 0) = true := by '''
  if split:
   ending+=f'''\n  apply valid_of_split (by decide +kernel)
  have h0 : Atlas.every check_{tag} 0 = true := rfl
'''
   for off in range(0,A,3):
    n=min(3,A-off)
    ending+=f'  have h{off+n} : Atlas.every check_{tag} {off+n} = true := extend (k:={off}) (n:={n}) h{off} block_{off}\n'
   ending+=f'  exact h{A}\n'
  else: ending+='decide +kernel\n'
  src+=ending+f'''#print axioms valid_{tag}
end RectangularH3.Packet.Crop
'''
  P(f'MidCropData{tag}.lean').write_text(src)
  stmt=f'  have h := grid (by decide) valid_{tag}' if extra else f'  have h := grid_rot (by decide) (by decide) valid_{tag}'
  common=f'''theorem grid_{tag} : GridSpan {a} {b} {c} (expected {a} {b} {c}) := by
{stmt}
  {proof[ori]}
#print axioms grid_{tag}
'''
  P(f'MidCropProof{tag}.inc').write_text(common)
print(len(names),*[('%d_%d_%d'%key) for key in names])
