#!/usr/bin/env python3
"""Emit bounded reduced-rank Lean sources from exact CORE_FANS receipts.
NumPy is only used to find witnesses; Lean must compare literal entries and
kernel-check all modular inverse entries. No generated proof is considered run.
"""
from pathlib import Path
import argparse,hashlib,json
import numpy as np
P=1009
p=argparse.ArgumentParser()
p.add_argument("receipts",type=Path)
p.add_argument("out",type=Path)
p.add_argument("--step",type=int,default=2)
p.add_argument("--only",type=int)
o=p.parse_args()
o.out.mkdir(parents=True,exist_ok=False)
catalog=[json.loads(s) for s in o.receipts.read_text().splitlines() if s]
assert len(catalog)==76 and len({tuple(r["v"]) for r in catalog})==76
assert 0<o.step<=8
def inv(A):
    n=len(A)
    A=np.hstack([A,np.eye(n,dtype=np.int64)])
    det=1
    for i in range(n):
        pivot=i+np.flatnonzero(A[i:,i])[0]
        if pivot!=i:
            A[[i,pivot]]=A[[pivot,i]]
            det=-det
        v=int(A[i,i])
        det=det*v%P
        A[i]=(A[i]*pow(v,-1,P))%P
        z=A[:,i].copy()
        z[i]=0
        A=(A-z[:,None]*A[i])%P
    assert np.array_equal(A[:,:n],np.eye(n,dtype=np.int64))
    return det,A[:,n:]
def pack(A):
    x=0
    for a in list(A.flat)[::-1]:
        a=int(a)
        assert 0<=a<P
        x=(x<<10)|a
    return f'⟨0x{x:x}, {A.shape[1]}⟩'
def write(stem,part,imports,ns,body):
    path=o.out/(stem+part+".lean")
    path.write_text("".join(f"import {x}\n" for x in imports)+f"""
namespace {ns}
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
"""+body+f"\nend\nend {ns}\n")
    return path.stem
plan=[]
for ix,r in enumerate(catalog):
    if o.only is not None and ix!=o.only: continue
    a,k,n,H,m,G,same=r["v"]
    R=a*n-H; T=a*m-G; s=k*n-H; w=s*G
    assert n>0 and m>0 and (not same or n==m)
    assert w>0 and r["ordered"]["cols"]==list(range(w))
    X=np.asarray([x for x,y in r["S"]],dtype=np.int64)
    Y=np.asarray([y for x,y in r["S"]],dtype=np.int64)
    XT=np.asarray([x for x,y in r["W"]],dtype=np.int64)
    YT=np.asarray([y for x,y in r["W"]],dtype=np.int64)
    F=np.asarray(r["F"],dtype=np.int64).T; J=np.asarray(r["J"],dtype=np.int64).T
    assert X.shape==(R,a) and F.shape==(a*m,G) and J.shape==(R,s)
    M=[]; tags=[]
    def row(tag,left,right):
        tags.append(tag)
        M.append(np.outer(left,right).ravel()%P)
    for l in range(R):
        for j in range(m):
            row(f".inr (.inr (.inl ({l},{j})))",J[l],X[l]@F[j::m])
        if same:
            for i in range(a):
                row(f".inr (.inr (.inr ({l},{i})))",J[l],Y[l]@F[i*m:(i+1)*m])
    for i in range(k):
        for u in range(n):
            v=(X[:,i]*Y[:,u]) @ J
            for j in range(m):
                row(f".inr (.inl (⟨{i},by decide⟩,{u},{j}))",v,F[i*m+j])
    C=np.asarray(M,dtype=np.int64)
    assert list(C.shape)==r["dims"]
    assert hashlib.sha256(json.dumps(C.tolist(),separators=(",",":")).encode()).hexdigest()==r["crc"]
    pick=r["ordered"]["rows"]
    assert len(set(pick))==w
    A=C[pick]
    det,V=inv(A)
    assert det==r["ordered"]["det"] and np.array_equal((V@A)%P,np.eye(w,dtype=np.int64))
    stem=f"CoreFanCert{ix:02d}W200"; ns=f"RectangularH3.FortyEight.SmallWide.Certificate{ix:02d}W200"
    ds="".join(f"def {key} : CorePacked200 := {pack(B)}\n" for key,B in
      [("xPack",X),("yPack",Y),("xtPack",XT),("ytPack",YT),("fPack",F),("jPack",J),("pivot",A),("inverse",V)])
    data=write(stem,"Data",["CoreFanPackedMinor200","Mathlib.Tactic.NormNum.Prime"],ns,ds)
    rd=f"""
def xInt (l : Fin {R}) (i : Fin {a}) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin {R}) (j : Fin {n}) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin {T}) (i : Fin {a}) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin {T}) (j : Fin {m}) : ℤ := ytPack.digit l.val j.val
def x (l : Fin {R}) (i : Fin {a}) : ZMod 1009 := xInt l i
def y (l : Fin {R}) (j : Fin {n}) : ZMod 1009 := yInt l j
def F : Matrix (Fin {a} × Fin {m}) (Fin {G}) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*{m}+ij.2.val) d.val
def J : Matrix (Fin {R}) (Fin {s}) (ZMod 1009) := jPack.matrix
def col : Fin {w} ≃ Fin {s} × Fin {G} := finProdFinEquiv.symm
def cols (i : Fin {m}) : Fin {n} := ⟨i.val%{n},Nat.mod_lt _ (by decide)⟩
def pick : Fin {w} → OrderedRows151 {a} {k} {n} {m} {R} {G} :=
  ![{", ".join(tags[j] for j in pick)}]
def extra := orderedExtra157 {str(bool(same)).lower()} cols y F
def reduced : Matrix (OrderedRows151 {a} {k} {n} {m} {R} {G}) (Fin {s} × Fin {G}) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin {T}) (Fin {a} × Fin {m}) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2
"""
    raw=write(stem,"Raw",[data,"CoreFanReducedFormula200","CoreFanPackedInjective200"],ns,rd)
    chunks=[]
    bounds=[]
    step=o.step
    for b in range((w+step-1)//step):
        invtest=f"""
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock{b} :
    ∀ i : Fin {w}, i.val/{step}={b} → ∀ j : Fin {w},
      corePackedMul200 {w} inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock{b}
"""
        a1=write(stem,"Inv"+str(b),[data],ns,invtest)
        rdtest=f"""
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock{b} :
    ∀ i : Fin {w}, i.val/{step}={b} → ∀ j : Fin {w},
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin {w}) (Fin {w}) (ZMod 1009)) i j := by
  decide +kernel
#print axioms receiptBlock{b}
"""
        a2=write(stem,"Read"+str(b),[raw],ns,rdtest)
        chunks.extend([a1,a2]);bounds.append(b)
    # Join one leaf per interval, without re-evaluating its numerical data.
    N=len(bounds)
    body=f"""
theorem verifyInv {''} :
    ∀ i j : Fin {w}, corePackedMul200 {w} inverse pivot i.val j.val = if i=j then 1 else 0 := by
  have each (b : Fin {N}) := show ∀ i : Fin {w}, i.val/{step}=b.val → ∀ j : Fin {w},
    corePackedMul200 {w} inverse pivot i.val j.val = if i=j then 1 else 0 from by
    fin_cases b
"""+''.join(f"    · exact inverseBlock{b}\n" for b in bounds)+f"""
  intro i j
  exact each ⟨i.val/{step},by have h := i.isLt; omega⟩ i rfl j

theorem readback : reduced.submatrix pick col = pivot.matrix := by
  have each (b : Fin {N}) := show ∀ i : Fin {w}, i.val/{step}=b.val → ∀ j : Fin {w},
    coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
      (pivot.matrix : Matrix (Fin {w}) (Fin {w}) (ZMod 1009)) i j from by
    fin_cases b
"""+''.join(f"    · exact receiptBlock{b}\n" for b in bounds)+f"""
  ext i j
  change (coreOrderedMatrix151 (k:={k}) x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J :
    Matrix (OrderedRows151 {a} {k} {n} {m} {R} {G}) (Fin {s} × Fin {G}) (ZMod 1009)) (pick i) (col j) = _
  rw [core_reduced_fast200]
  exact each ⟨i.val/{step},by have h := i.isLt; omega⟩ i rfl j

theorem literalReducedRank : Function.Injective reduced.mulVec :=
  core_packed_injective200 reduced pick col pivot inverse readback verifyInv

#print axioms literalReducedRank
"""
    last=write(stem,"Rank",chunks,ns,body)
    plan.append(dict(index=ix,recipe=r["v"],rank=w,first=[data,raw],leaves=chunks,final=last))
(o.out/"PLAN.json").write_text(json.dumps(plan,indent=2)+"\n")
print(f"{len(plan)} reduced rank source packages, {sum(len(q['leaves']) for q in plan)} numeric leaves; not verified")
