#!/usr/bin/env python3
"""Generate exact local data for receiver 1, seat 37 of (17,71,128)."""
from pathlib import Path
import hashlib
import json
import sys
R=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp/h3-paired-general186/two')
N=Path(sys.argv[2]) if len(sys.argv)>2 else Path('/tmp/h3-w188/twodata/Seat36Normalized188.json')
D=json.loads((R/'Pinned17128Geometry.json').read_text())
S=D['receivers'][1]['slots'][37]
A=json.loads(N.read_text())['charts']
p=65521
assert (D['a'],D['b'],D['c'],D['rank'])==(17,71,128,722)
def raw(i):
    return [pow(48271,71*i+j+1,2147483647)%p for j in range(71)]
def tr(A): return [list(x) for x in zip(*A)]
def I(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mul(A,B):
    return [[sum(a*b for a,b in zip(r,c,strict=True))%p for c in tr(B)] for r in A]
def inv(A):
    n=len(A)
    M=[r+e for r,e in zip(A,I(n),strict=True)]
    det=1
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        if j!=i: M[i],M[j]=M[j],M[i]; det=-det
        det=det*M[i][i]%p
        M[i]=[(a*pow(M[i][i],-1,p))%p for a in M[i]]
        for j in range(n):
            if j!=i:
                c=M[j][i]
                M[j]=[(a-c*b)%p for a,b in zip(M[j],M[i],strict=True)]
    B=[r[n:] for r in M]
    assert mul(A,B)==I(n)
    return B,det

def chart(A,n):
    k=len(A[0])-n
    P=[r[:n] for r in A]; B=[r[n:] for r in A]
    V,_=inv(P); U=[[(-a)%p for a in r] for r in mul(V,B)]
    W=U+I(k)
    assert mul(A,W)==[[0]*k for _ in range(n)]
    return W,dict(pivot=P,free=B,upper=U,inverse=V)

def arr(A):
    return '#[\n'+',\n'.join('  #['+','.join(map(str,row))+']' for row in A)+'\n]'
def write(name,body):
    Path(name+'.lean').write_text(body)
def asarr(x):
    return '#['+','.join(map(str,x))+']'

starts=[sum(D['owner_counts'][:i]) for i in range(18)]
assert starts[-1]==722
def owner(i):return [raw(j) for j in range(starts[i],starts[i+1])]
q=A['receiver']['U']+I(29)
assert A['receiver']['A']==owner(1)
normed={}; pure=[]; tags=[]; order=[]; pure_order=0; tails={}
for t in S['tickets']:
    i=t['owner']; j=(i+1)%17
    q1=A[f'successor{i}']['U']+I(A[f'successor{i}']['k'])
    assert owner(j)==A[f'successor{i}']['A']
    H=A[f'donor{i}']
    assert H['A']==tr(mul(owner(i),q1))
    W=H['U']+I(H['k'])
    r=t['combination']
    n=len(r['earlier']); k=r['dimension']
    b=r['earlier'][0]-starts[i]
    assert b==len(r['core'])
    T,td=chart(W[b:b+n],n)
    tails[i]=dict(n=n,k=k,start=b,**td)
    normed[i]=mul(tr(mul(W[:b],T)),owner(i)[:b])
    ps=[t['eval'],*t['pure']]
    pure+=ps; tags += [t['eval']]*(len(ps)+k)
    order += list(range(pure_order,pure_order+len(ps)))
    pure_order+=len(ps)
    order += list(range(26,27)) if i==16 else list(range(27,29))
pure+=S['completion']; tags+=S['completion']
order+=list(range(pure_order,26))
assert len(pure)==26 and len(tags)==29 and sorted(order)==list(range(29))
assert order==[0,1,2,3,4,5,6,7,8,26,9,10,11,12,13,14,15,27,28,16,17,18,19,20,21,22,23,24,25]
sit=[raw(i) for i in pure]+normed[16]+normed[15]
rows=[sit[j] for j in order]
E=mul(rows,q); Ev,det=inv(E)
assert det!=0
print(f'Seat37: one common seed, shared five charts, two new tail frames, determinant {det} mod {p}.')
for i,td in tails.items():
    assert (i,td['n'],td['k']) in [(16,13,1),(15,12,2)]
    defs='\n'.join(f'def {k} : Digits := {arr(v)}\n' for k,v in td.items() if k in ['pivot','free','upper','inverse'])
    write(f'Seat37Tail{i}Data194',f'''import TwoTicketNumeric188

namespace RectangularH3.SmallWide.Split188.Seat37Tail{i}
open Matrix
{defs}
private theorem inverseOK : ∀ x y : Fin {td['n']},
    checkMul {td['n']} pivot inverse x.val y.val = if x = y then 1 else 0 := by decide +kernel
private theorem normalOK : ∀ x : Fin {td['n']}, ∀ y : Fin {td['k']},
    (checkMul {td['n']} pivot upper x.val y.val + digit free x.val y.val) % 65521 = 0 := by decide +kernel

theorem rightInverse : (matrixOf pivot : Matrix (Fin {td['n']}) (Fin {td['n']}) Q) * matrixOf inverse = 1 :=
  check_inverse_sound _ _ inverseOK

theorem normal : (matrixOf pivot : Matrix (Fin {td['n']}) (Fin {td['n']}) Q) * matrixOf upper =
    -(matrixOf free : Matrix (Fin {td['n']}) (Fin {td['k']}) Q) :=
  check_normal_sound _ _ _ normalOK
#print axioms rightInverse
#print axioms normal
end RectangularH3.SmallWide.Split188.Seat37Tail{i}
''')
m_extra=[raw(i) for i in S['completion']]
write('Seat37Numeric194',f'''import TwoTicketNumeric188
import TwoTicketNormalize188

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix RectangularH3.SmallWide.Split186

def extraRows : Digits := {arr(m_extra)}
def normalRows : Digits := {arr(rows)}
def normalTicket16 : Digits := {arr(normed[16])}
def normalTicket15 : Digits := {arr(normed[15])}
def normalSeat : Digits := {arr(E)}
def normalInv : Digits := {arr(Ev)}

set_option maxHeartbeats 5000000 in
private theorem checkInverse : ∀ i j : Fin 29,
    checkMul 29 normalSeat normalInv i.val j.val = if i = j then 1 else 0 := by
  decide +kernel

theorem normalized_seat_nonzero :
    (matrixOf normalSeat : Matrix (Fin 29) (Fin 29) Q).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  exact det_ne_of_rightInverse (check_inverse_sound normalSeat normalInv checkInverse)
#print axioms normalized_seat_nonzero
end RectangularH3.SmallWide.Split188.Seat37
''')
Path('seat37-replay.json').write_text(json.dumps(dict(det=det,pure=pure,order=order,tags=tags,normalized=A['receiver']['U']),separators=(',',':'))+'\n')
