"""Regenerate PacketShiftSample.lean or print wider candidate plans.

Usage: python3 generate_shift_samples.py > sample.lean
       python3 generate_shift_samples.py --all-plans > candidates.txt

The search is only an untrusted proposer; Lean checks each stored witness.
Candidate rows from --all-plans are not an aggregate Lean certificate.
"""
import sys
from functools import lru_cache
@lru_cache(None)
def candidates(m,d,mode):
 out=[]
 if d<0:return out
 for N in ([m] if mode==0 else ([d+1,m] if mode==1 else list(range(d+1,m-d))+[m])):
  if not (N==m or d+1<=N<=m-d-1):continue
  for t in range(0,d+1):
   if t==0 and not N==m:continue
   out.append((t*(d+N-t),t,N,m-N,d,m))
 return sorted(out)
def ok(prev,v,k,e):
 s,t,N,n,d,m=v;S,T,P,l,D,M=prev
 if m-t>e or P>e or d-t+1>k or (n and d+1>k) or (T and D+1>k):return False
 if P+m-t>e and T+d-t+2>k:return False
 if P+n>e and T+d+2>k:return False
 if T+m-t>e and D+d-t+2>k:return False
 if T+n>e and D+d+2>k:return False
 return True
def test(a,b,c,r,mode=0,shift=2):
 M=[(i+1)*r//a-i*r//a for i in range(a)]
 C=[]
 for i in range(a):
  g=(i+shift)%a
  m=M[i];p=M[(i+1)%a];d=m+p-b
  k=b-M[g];e=c-M[g]-M[g-1];X=k*e-r+M[g]+M[g-1];D=m*d-X
  C.append((candidates(m,d,mode),k,e,D))
  if not C[-1][0]:return False
 if sum(V[3] for V in C)<0:return False
 j=min(range(a),key=lambda i:C[i][3])
 C=C[j:]+C[:j]
 for start in C[0][0]:
  prev=[(start,[start])]
  for i in range(1,a):
   candidates_,k,e,D=C[i];cur=[]
   for v in candidates_:
    if v[0]>D+prev[0][0][0]:break
    for p,history in prev:
     if v[0]>D+p[0]:break
     if ok(p,v,k,e):
      cur.append((v,history+[v]))
      break
   if not cur:break
   prev=list(reversed(cur))
  else:
   _,k,e,D=C[0]
   for p,history in prev:
    if start[0]<=D+p[0] and ok(p,start,k,e):
     return history[a-j:]+history[:a-j]
 return False
def gen():
 for a in range(13,25):
  for b in range(a,65):
   L=a+b-2
   for c in range(L+5,2*L-5):
    r=(a*b*c+L+c-1)//(L+c)
    if r%a==0:continue
    yield a,b,c,r

def emitted(a,b,c,r,h):
 assert len(h)==a
 code=sum((x[1]+64*x[3])*4096**i for i,x in enumerate(h))
 M=[(i+1)*r//a-i*r//a for i in range(a)]
 for i in range(a):
  j=(i+1)%a;p=(i+2)%a;g=(i+3)%a
  def blocks(i):
   t=(code//4096**i)%64;n=(code//4096**i//64)%64;u=M[i]-t-n;d=M[i]+M[(i+1)%a]-b
   assert 0<=t<=d<t+u and (n==0 or d<n)
   return d,t,u,n
  d,t,u,n=blocks(j)
  D,T,U,N=blocks(i)
  k=b-M[g];e=c-M[g]-M[p]
  if not (M[g]+M[p]>=b and u+n<=e and T+U<=e and M[g]+M[p]<=r):return 0
  if not (d-t+1<=k and (n==0 or d+1<=k) and (T==0 or D+1<=k) and T+1<=k):return 0
  if T+U+u+n>e and T+d-t+2>k:return 0
  if T+U+n>e and T+d+2>k:return 0
  if T+u+n>e and D+d-t+2>k:return 0
  if T+n>e and D+d+2>k:return 0
  assert k*e<=r-M[g]-M[p]+u*(d-t)+n*d+T*D+U*T
 return code

if __name__!='__main__':
    raise SystemExit('run as a script')
all_plans = sys.argv[1:]==['--all-plans']
plan={}
for a,b,c,r in gen():
    key=a,r%a
    if not all_plans and key in plan:
        continue
    h=test(a,b,c,r,2)
    if not h:continue
    code=emitted(a,b,c,r,h)
    if not code:continue
    if all_plans:
        print(a,b,c,code)
    else:
        plan[key]=(b,c,code)
if all_plans:
    raise SystemExit(0)
assert set(plan)=={(a,i) for a in range(13,25) for i in range(1,a)}
print('''import PacketShiftTest

/-! Each row lists one distinct lower witness for each nonzero rank
residue. This is existence in each residue, not coverage of every key. -/
namespace RectangularH3.Packet.Shift.Sample

abbrev Entry := Nat × Nat × Nat

def rows : Nat → List Entry''')
for a in range(13,25):
    print(f'  | {a} => [')
    print(',\n'.join('      ('+','.join(map(str,plan[a,i]))+')' for i in range(1,a))+']')
print('''  | _ => []

def atResidue (a i : Nat) : Entry := (rows a)[i-1]?.getD (0,0,0)

def verify (a j : Nat) : Bool :=
  let x := atResidue a (j+1)
  let b := x.1
  let c := x.2.1
  let l := a+b-2
  Nat.ble a b && Nat.ble b 64 && Nat.ble (b+1) c && Nat.ble (c+1) ((a-1)*(b-1)) &&
  Nat.ble (l+5) c && Nat.ble (c+6) (2*l) && Atlas.rank a b c % a == j+1 &&
  check a b c x.2.2

set_option maxHeartbeats 2000000
set_option maxRecDepth 2400''')
for a in range(13,25):
    print(f'theorem row{a} : Atlas.every (verify {a}) {a-1} = true := by decide +kernel')
print('''
theorem complete {a i : Nat} (ha : 13 ≤ a) (ha' : a ≤ 24) (hl : 0<i) (hu : i<a) :
    verify a (i-1) = true := by
  have he : Atlas.every (verify a) (a-1) = true := by
    have h : '''+' ∨ '.join(f'a={a}' for a in range(13,25))+''' := by omega
    rcases h with '''+' | '.join('rfl' for _ in range(12)))
for a in range(13,25):print(f'    · exact row{a}')
print('''  exact Atlas.every_ok he (i-1) (by omega)

#print axioms complete
end RectangularH3.Packet.Shift.Sample''')
