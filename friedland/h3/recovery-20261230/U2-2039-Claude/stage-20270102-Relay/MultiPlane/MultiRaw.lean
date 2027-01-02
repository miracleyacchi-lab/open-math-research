import EvenDivisorGlobalLocalData2039
import EvenDivisorConcreteFaceCertificate2039

namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 10000000
set_option Elab.async false

/-- The original cyclic s-plane layout. Offsets 0, 1..s-q-2,
s-q-1, s-q..s-1 are respectively own, extra, partial source, prior.
This partitions all original s*m marked points, without reuse within
one candidate local face. -/
abbrev HalfDivTagsMulti (s q:ℕ):=Fin 1⊕(Fin (s-q-2)⊕(Fin 1⊕Fin q))

def halfDivOffsetMulti {s q:ℕ} (hs:3≤s) (hq:q+2≤s) : HalfDivTagsMulti s q→Fin s
  | .inl _=>⟨0,by omega⟩
  | .inr (.inl i)=>⟨i.val+1,by have :=i.isLt;omega⟩
  | .inr (.inr (.inl _))=>⟨s-q-1,by omega⟩
  | .inr (.inr (.inr j))=>⟨s-q+j.val,by have :=j.isLt;omega⟩

def halfDivOffsetEquivMulti {s q:ℕ} (hs:3≤s) (hq:q+2≤s) : HalfDivTagsMulti s q≃Fin s :=
  Equiv.ofBijective (halfDivOffsetMulti hs hq) (by
    constructor
    · intro i j h
      have hh:=congrArg Fin.val h
      rcases i with i|i|i|i <;> rcases j with j|j|j|j <;>
        have hi:=i.isLt <;> have hj:=j.isLt <;> simp only [halfDivOffsetMulti] at hh
      all_goals try (exfalso;omega)
      all_goals simp only [Sum.inl.injEq,Sum.inr.injEq];apply Fin.ext;omega
    · intro i
      have hi:=i.isLt
      by_cases h0:i.val=0
      · exact ⟨.inl 0,Fin.ext h0.symm⟩
      by_cases hE:i.val<s-q-1
      · refine ⟨.inr (.inl ⟨i.val-1,by omega⟩),Fin.ext ?_⟩
        change i.val-1+1=i.val
        omega
      by_cases hS:i.val=s-q-1
      · exact ⟨.inr (.inr (.inl 0)),Fin.ext hS.symm⟩
      · refine ⟨.inr (.inr (.inr ⟨i.val-(s-q),by omega⟩)),Fin.ext ?_⟩
        change s-q+(i.val-(s-q))=i.val
        omega)

def halfDivShiftMulti {s:ℕ} (g i:Fin s):Fin s :=
  ⟨if g.val+i.val<s then g.val+i.val else g.val+i.val-s,by
    have hg:=g.isLt;have hi:=i.isLt;split_ifs <;> omega⟩

def halfDivShiftEquivMulti {s:ℕ} (g:Fin s):Fin s≃Fin s where
  toFun:=halfDivShiftMulti g
  invFun i:=⟨if g.val≤ i.val then i.val-g.val else s+i.val-g.val,by
    have hg:=g.isLt;have hi:=i.isLt;split_ifs <;> omega⟩
  left_inv:=by
    intro i;apply Fin.ext
    have hg:=g.isLt;have hi:=i.isLt
    simp only [halfDivShiftMulti]
    split_ifs <;> omega
  right_inv:=by
    intro i;apply Fin.ext
    have hg:=g.isLt;have hi:=i.isLt
    simp only [halfDivShiftMulti]
    split_ifs <;> omega

def halfDivPlaneEquivMulti {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s):HalfDivTagsMulti s q≃Fin s :=
  (halfDivOffsetEquivMulti hs hq).trans (halfDivShiftEquivMulti g)

def halfDivOwnTagMulti {s q:ℕ}:HalfDivTagsMulti s q:=.inl 0
def halfDivSourceTagMulti {s q:ℕ}:HalfDivTagsMulti s q:=.inr (.inr (.inl 0))
def halfDivExtraTagMulti {s q:ℕ} (j:Fin (s-q-2)):HalfDivTagsMulti s q:=.inr (.inl j)
def halfDivPriorTagMulti {s q:ℕ} (j:Fin q):HalfDivTagsMulti s q:=.inr (.inr (.inr j))

def halfDivSuccessorMulti {s:ℕ} (hs:3≤s) (g:Fin s):Fin s:=halfDivShiftMulti g ⟨1,by omega⟩
def halfDivPartTargetMulti {s q:ℕ} (_hs:3≤s) (hq:q+2≤s) (g:Fin s):Fin s:=
  halfDivShiftMulti g ⟨q+1,by omega⟩

theorem halfDiv_own_planeMulti {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s):
    halfDivPlaneEquivMulti hs hq g halfDivOwnTagMulti=g := by
  apply Fin.ext
  change (if g.val+0<s then g.val+0 else g.val+0-s)=g.val
  simp [g.isLt]

theorem halfDiv_source_targetMulti {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s):
    halfDivPartTargetMulti hs hq (halfDivPlaneEquivMulti hs hq g halfDivSourceTagMulti)=g := by
  apply Fin.ext
  change (if (if g.val+(s-q-1)<s then g.val+(s-q-1) else g.val+(s-q-1)-s)+(q+1)<s
    then (if g.val+(s-q-1)<s then g.val+(s-q-1) else g.val+(s-q-1)-s)+(q+1)
    else (if g.val+(s-q-1)<s then g.val+(s-q-1) else g.val+(s-q-1)-s)+(q+1)-s)=g.val
  have hg:=g.isLt
  split_ifs <;> omega


def toEarlier {s q:ℕ} (hq:q+2≤s) (g:Fin s) (j:Fin q) : Fin s :=
  halfDivShiftMulti g ⟨j.val+1,by omega⟩

theorem multi_prior_eq {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s) (j:Fin q):
    toEarlier hq (halfDivPlaneEquivMulti hs hq g halfDivSourceTagMulti) j=
      halfDivPlaneEquivMulti hs hq g (halfDivPriorTagMulti j) := by
  apply Fin.ext
  change (halfDivShiftMulti (halfDivShiftMulti g ⟨s-q-1,by omega⟩) ⟨j.val+1,by omega⟩).val=
    (halfDivShiftMulti g ⟨s-q+j.val,by omega⟩).val
  have hg:=g.isLt
  have hj:=j.isLt
  simp only [halfDivShiftMulti]
  split_ifs <;> omega

def nextFace {s q:ℕ} (hq:q+2≤s) (g:Fin s) (j:Fin q) : Fin s :=
  halfDivShiftMulti g ⟨j.val+1,by omega⟩

theorem multi_source_eq {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s) (j:Fin q):
    halfDivPlaneEquivMulti hs hq (nextFace hq g j) halfDivSourceTagMulti=
      halfDivPlaneEquivMulti hs hq g (halfDivPriorTagMulti j) := by
  apply Fin.ext
  change (halfDivShiftMulti (halfDivShiftMulti g ⟨j.val+1,by omega⟩) ⟨s-q-1,by omega⟩).val=
    (halfDivShiftMulti g ⟨s-q+j.val,by omega⟩).val
  have hg:=g.isLt
  have hj:=j.isLt
  simp only [halfDivShiftMulti]
  split_ifs <;> omega

theorem multi_return_eq {s q:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s) (j:Fin q):
    halfDivPlaneEquivMulti hs hq (nextFace hq g j) (halfDivPriorTagMulti j.rev)=g := by
  apply Fin.ext
  change (halfDivShiftMulti (halfDivShiftMulti g ⟨j.val+1,by omega⟩)
    ⟨s-q+j.rev.val,by have :=j.rev.isLt;omega⟩).val=g.val
  have hg:=g.isLt
  have hj:=j.isLt
  simp only [halfDivShiftMulti,Fin.rev]
  split_ifs <;> omega

def halfDivMarkMulti {s m:ℕ} (g:Fin s):Fin m↪Fin (s*m):=
  ⟨fun i=>finProdFinEquiv (g,i),by
    intro i j h;exact congrArg Prod.snd (finProdFinEquiv.injective h)⟩

def halfDivTaggedMarkMulti {s q m:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s) (tag:HalfDivTagsMulti s q):Fin m↪Fin (s*m):=
  halfDivMarkMulti (halfDivPlaneEquivMulti hs hq g tag)

def halfDivExtraMarkMulti {s q m:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s):Fin ((s-q-2)*m)→Fin (s*m):=
  fun i=>let p:Fin (s-q-2)×Fin m:=finProdFinEquiv.symm i
    halfDivTaggedMarkMulti hs hq g (halfDivExtraTagMulti p.1) p.2

def halfDivPriorMarkMulti {s q m:ℕ} (hs:3≤s) (hq:q+2≤s) (g:Fin s):Fin (q*m)→Fin (s*m):=
  fun i=>let p:Fin q×Fin m:=finProdFinEquiv.symm i
    halfDivTaggedMarkMulti hs hq g (halfDivPriorTagMulti p.1) p.2

abbrev HalfDivRawMulti (s m B c:ℕ):=Fin (s*m)⊕((Fin (s*m)×Fin B)⊕(Fin (s*m)×Fin c))

def halfDivRawTMulti {K:Type} {s m B c:ℕ} (p:HalfDivRawMulti s m B c→K) (i:Fin (s*m)):K:=p (.inl i)
def halfDivRawYMulti {K:Type} {s m B c:ℕ} (p:HalfDivRawMulti s m B c→K) (i:Fin (s*m)) (b:Fin B):K:=p (.inr (.inl (i,b)))
def halfDivRawZMulti {K:Type} {s m B c:ℕ} (p:HalfDivRawMulti s m B c→K) (i:Fin (s*m)) (f:Fin c):K:=p (.inr (.inr (i,f)))

/-- One original physical local witness is reused on all s rotated
plane labelings. The prior and extra coordinates use the same exact
Fin-product indexing as the later physical certificate. -/
def halfDivRawWitnessMulti {s q m B k c R:ℕ} (hs:3≤s) (hq:q+2≤s)
    (d:HalfDivPhysicalLocalData2039 m ((s-q-2)*m) B k c R q) (g:Fin s):HalfDivRawMulti s m B c→ℂ :=
  let p (i:Fin (s*m)) : HalfDivTagsMulti s q×Fin m:=
    let p:Fin s×Fin m:=finProdFinEquiv.symm i
    ((halfDivPlaneEquivMulti hs hq g).symm p.1,p.2)
  let t (tag:HalfDivTagsMulti s q) (i:Fin m):ℂ:=match tag with
    | .inl _=>d.ownT i
    | .inr (.inl _)=>0
    | .inr (.inr (.inl _))=>d.ts i
    | .inr (.inr (.inr j))=>d.tp j i
  let y (tag:HalfDivTagsMulti s q) (i:Fin m) (b:Fin B):ℂ:=match tag with
    | .inl _=>d.yo i b
    | .inr (.inl j)=>d.ye (finProdFinEquiv (j,i)) b
    | .inr (.inr (.inl _))=>d.ys i b
    | .inr (.inr (.inr j))=>d.yp j i b
  let z (tag:HalfDivTagsMulti s q) (i:Fin m) (f:Fin c):ℂ:=match tag with
    | .inl _=>d.zo i f
    | .inr (.inl j)=>d.ze (finProdFinEquiv (j,i)) f
    | .inr (.inr (.inl _))=>d.zs i f
    | .inr (.inr (.inr j))=>d.zp (finProdFinEquiv (j,i)) f
  Sum.elim (fun i=>t (p i).1 (p i).2)
    (Sum.elim (fun (i,b)=>y (p i).1 (p i).2 b) (fun (i,f)=>z (p i).1 (p i).2 f))

/-- The fixed literal witness reads, consumed by the common raw rank
proof; there is no separate quotient witness copy. -/
theorem halfDiv_raw_witness_readMulti {s q m B k c R:ℕ} (hs:3≤s) (hq:q+2≤s)
    (d:HalfDivPhysicalLocalData2039 m ((s-q-2)*m) B k c R q) (g:Fin s) :
  let p:=halfDivRawWitnessMulti hs hq d g
  let T:=halfDivRawTMulti p
  let Y:=halfDivRawYMulti p
  let Z:=halfDivRawZMulti p
  let J0:=halfDivTaggedMarkMulti hs hq g halfDivOwnTagMulti
  let J1:=halfDivTaggedMarkMulti hs hq g halfDivSourceTagMulti
  let JE:=halfDivExtraMarkMulti hs hq g
  let JP:=halfDivPriorMarkMulti hs hq g
  (T∘J0=d.ownT) ∧ (Y∘J0=d.yo) ∧ (Z∘J0=d.zo) ∧ (T∘J1=d.ts) ∧ (Y∘J1=d.ys) ∧ (Z∘J1=d.zs) ∧
    (Y∘JE=d.ye) ∧ (Z∘JE=d.ze) ∧ (Z∘JP=d.zp) ∧
    (∀ j,T∘halfDivTaggedMarkMulti hs hq g (halfDivPriorTagMulti j)=d.tp j) ∧
    (∀ j,Y∘halfDivTaggedMarkMulti hs hq g (halfDivPriorTagMulti j)=d.yp j) := by
  dsimp only
  simp only [funext_iff,Equiv.symm_apply_apply,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,halfDivRawTMulti,halfDivRawYMulti,halfDivRawZMulti,halfDivRawWitnessMulti,
    halfDivTaggedMarkMulti,halfDivMarkMulti,halfDivExtraMarkMulti,halfDivPriorMarkMulti,
    Function.comp_apply,
    halfDivOwnTagMulti,halfDivSourceTagMulti,halfDivExtraTagMulti,halfDivPriorTagMulti]
  have fr {u v:ℕ} (x:Fin (u*v)) : finProdFinEquiv (x.divNat,x.modNat)=x := finProdFinEquiv.apply_symm_apply x
  simp [fr]

#print axioms halfDiv_own_planeMulti
#print axioms halfDiv_source_targetMulti
#print axioms multi_prior_eq
#print axioms multi_source_eq
#print axioms multi_return_eq
#print axioms halfDiv_raw_witness_readMulti
end
end RectangularH3.EvenDivisor
