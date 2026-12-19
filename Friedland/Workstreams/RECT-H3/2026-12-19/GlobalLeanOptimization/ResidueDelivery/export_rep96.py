from pathlib import Path
import json, sys
import numpy as np
import rep25_raw_exact as x
g=0
d1,d2=(g-2)%x.a,(g-3)%x.a
heads=np.concatenate((x.donor[g],x.donor[(g-1)%x.a]))
ids=np.concatenate((x.donor[d1],x.donor[d2]))[:96]
P=x.PY[g]
Z,zpv=x.quotient(x.T[heads],x.T)
assert x.ell[g]==64
pr=P[ids,:2].T
zr=Z[ids,:].T
Dfull=x.mod(pr[np.arange(96)//64]*zr[np.arange(96)%64])
B11=Dfull[:48,:48]; B12=Dfull[:48,48:]; B21=Dfull[48:,:48]; B22=Dfull[48:,48:]
def lu(B):
    U=B.copy()
    L=np.eye(len(U))
    for j in range(len(U)):
        assert U[j,j]
        L[j+1:,j]=x.mod(U[j+1:,j]*x.inv(U[j,j]))
        U[j+1:]=x.mod(U[j+1:]-L[j+1:,j:j+1]*U[j])
    assert np.array_equal(x.mod(L@U),B)
    assert not (np.triu(L,1).any() or np.tril(U,-1).any())
    return L,U,np.array([x.inv(v) for v in U.diagonal()])
l,u,ui=lu(B11)
# Solve E L U = C with two triangular forward/back substitutions.
# Neither the generator nor the Lean checker constructs a matrix inverse.
W=np.zeros_like(B21)
for j in range(48):
    W[:,j]=x.mod((B21[:,j]-W[:,:j]@u[:j,j])*ui[j])
E=np.zeros_like(B21)
for j in reversed(range(48)):
    E[:,j]=x.mod(W[:,j]-E[:,j+1:]@l[j+1:,j])
S=x.mod(B22-E@B12)
assert x.digest(B11)=="10e4e317f67d835d7f553711617fee0e2bb6ecb013eec222633f2d5b192b39f0"
assert x.digest(S)=="13a59402c52d584ff4e55ec41d06e5f9b3572b21a772ff99d19ef67681017032"
assert np.array_equal(x.mod(E@B11),B21)
assert np.array_equal(x.mod(E@B12+S),B22)
l2,u2,ui2=lu(S)
root=Path('/tmp/h3-braid-laurent-audit')
def fmt(v):
    if isinstance(v,np.ndarray): return '#['+','.join(fmt(k) for k in v)+']'
    return str(int(v))
data={
  'mid':pr, 'third':zr, 'labels':ids, 'pivotL':l,'pivotU':u,'pivotInv':ui,
  'elim':E,'schur':S,'schurL':l2,'schurU':u2,'schurInv':ui2,
}
jsonP=root/'REP25-g0-first96.json'
jsonP.write_text(json.dumps(dict(
  field=x.prime,g0=0,rawShape=[2560,2564],first96=x.digest(Dfull),
  pivot48=x.digest(B11),schur48=x.digest(S),
  fixedRawY=x.digest(x.Y),fixedRawZ=x.digest(x.T),
  **{n:v.astype(int).tolist() for n,v in data.items()}),separators=(',',':')))
if '--json-only' in sys.argv:
    print(jsonP,x.digest(Dfull))
    sys.exit(0)
header='''import BraidBlockCert
open scoped BigOperators
namespace BraidRep96Data
open BraidBlockCertAudit
abbrev N := Fin 48
abbrev F := ZMod 1009
'''
lines=[]
for n,v in data.items():
    if v.ndim==2:
        def body(M):
            return '#[\n'+',\n'.join('  '+fmt(q) for q in M)+'\n]'
        lines.append(f'def {n}Vals : Array (Array ℕ) := '+body(v)+'\n')
    else:
        lines.append(f'def {n}Vals : Array ℕ := '+fmt(v)+'\n')
    if n not in ['mid','third','labels']:
        if v.ndim==2: lines.append(f'def {n} (i j : N) : ℕ := ({n}Vals[i.val]!)[j.val]!\n')
        else: lines.append(f'def {n} (i : N) : ℕ := {n}Vals[i.val]!\n')
footer='''
/-- Literal first96: first 96 ordinary exterior labels in the unchanged
row matrix of receiver 0, in the two chosen middle coordinates. -/
def rawEntry (i j : Fin 96) : ℕ :=
  ((midVals[i.val/64]!)[j.val]! * (thirdVals[i.val%64]!)[j.val]!)%1009

def block (shiftRow shiftCol : ℕ) (i j : N) : ℕ :=
  rawEntry ⟨(i.val+shiftRow)%96,Nat.mod_lt _ (by decide)⟩
    ⟨(j.val+shiftCol)%96,Nat.mod_lt _ (by decide)⟩
def P := block 0 0
def B := block 0 48
def C := block 48 0
def D := block 48 48

end BraidRep96Data
'''
(root/'BraidRep96Data.lean').write_text(header+'\n'.join(lines)+footer)

names=[
 ("P", "pivotL", "pivotU", "P", None),
 ("S", "schurL", "schurU", "schur", None),
 ("E", "elim", "P", "C", None),
 ("D", "elim", "B", "D", "schur"),
]
for tag,left,right,out,add in names:
  middle=f'(∑ k, {left} i k * {right} k j)'
  if add: middle=f'({middle}+{add} i j)'
  (root/f'BraidRep96{tag}.lean').write_text(f'''import BraidRep96Data
open scoped BigOperators
namespace BraidRep96Data
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem product{tag} : ∀ i j : N, {middle}%1009={out} i j := by decide

#print axioms product{tag}
end BraidRep96Data
''')
print(jsonP,x.digest(Dfull))
