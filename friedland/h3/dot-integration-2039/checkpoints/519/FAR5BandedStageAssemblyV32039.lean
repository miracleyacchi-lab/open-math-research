import FAR5BandedEliminationCertificateV32039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {m n T : ℕ}

/-- Actual stored stages use literal contiguous original column windows.
The new pivot labels across all stages are an equivalence with all
original columns, and each prior pivot has earlier stage, start within
the new window and old upper endpoint ≤ the new upper endpoint. -/
structure BandedStageData where
  lo : Fin T→ℕ
  len : Fin T→ℕ
  origCount : Fin T→ℕ
  priorCount : Fin T→ℕ
  newCount : Fin T→ℕ
  bound : ∀t,lo t+len t≤n
  pivots : (Σt:Fin T,Fin (newCount t))≃Fin n
  original : ∀t,Fin (origCount t)→Fin m
  prior : ∀t,Fin (priorCount t)→Fin n
  priorStage : ∀t j,(pivots.symm (prior t j)).1.val<t.val
  priorLower : ∀t j,lo t≤(prior t j).val
  priorUpper : ∀t j,lo (pivots.symm (prior t j)).1+len (pivots.symm (prior t j)).1≤lo t+len t
  localU : ∀t,Matrix (Fin (newCount t)) (Fin (len t)) K
  coef : ∀t,Matrix (Fin (newCount t)) (Fin (origCount t)⊕Fin (priorCount t)) K
  pivotInWindow : ∀t j,lo t≤(pivots ⟨t,j⟩).val ∧ (pivots ⟨t,j⟩).val<lo t+len t
  diagonal : ∀t j,localU t j ⟨(pivots ⟨t,j⟩).val-lo t,by have h:=pivotInWindow t j;omega⟩=1
  zeroLeft : ∀t j v,lo t+v.val<(pivots ⟨t,j⟩).val→localU t j v=0

namespace BandedStageData
variable (S : BandedStageData (K:=K) (m:=m) (n:=n) (T:=T))

def window (t:Fin T) : Fin (S.len t)↪Fin n :=
  ⟨fun j=>⟨S.lo t+j.val,by have h:=S.bound t;have hj:=j.isLt;omega⟩,
    fun x y he=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

theorem windowRead (t:Fin T) (j:Fin n) : j∈Set.range (S.window t) ↔ S.lo t≤j.val ∧ j.val<S.lo t+S.len t := by
  constructor
  · rintro ⟨v,rfl⟩
    change S.lo t≤S.lo t+v.val ∧ S.lo t+v.val<S.lo t+S.len t
    have h:=v.isLt
    omega
  · intro h
    let v : Fin (S.len t) := ⟨j.val-S.lo t,by omega⟩
    refine ⟨v,Fin.ext ?_⟩
    change S.lo t+(j.val-S.lo t)=j.val
    omega

/-- Global pivot row is literal zero extension of its local stored
stage row. Every pivot label reads back its exact original stage. -/
def U : Matrix (Fin n) (Fin n) K := fun i j=>
  let z:=S.pivots.symm i
  Function.extend (S.window z.1) (S.localU z.1 z.2) (fun _=>0) j

theorem Uread (t:Fin T) (i:Fin (S.newCount t)) (j:Fin (S.len t)) :
    S.U (S.pivots ⟨t,i⟩) (S.window t j)=S.localU t i j := by
  unfold U
  rw [Equiv.symm_apply_apply]
  exact (S.window t).injective.extend_apply _ _ _

theorem Uoutside (i j:Fin n) (h:j∉Set.range (S.window (S.pivots.symm i).1)) : S.U i j=0 := by
  unfold U
  exact Function.extend_apply' _ _ _ h

private theorem sigmaPivotEta2039 {I:Type*} {F:I→Type*} (z:Σt:I,F t) :
    (⟨z.1,z.2⟩ : Σt:I,F t)=z := by
  cases z
  rfl

theorem Udiag (i:Fin n) : S.U i i=1 := by
  let z:=S.pivots.symm i
  have hi:S.pivots ⟨z.1,z.2⟩=i:=
    (congrArg S.pivots (sigmaPivotEta2039 z)).trans (S.pivots.apply_symm_apply i)
  have hwin:=S.pivotInWindow z.1 z.2
  -- Keep the identical literal Sigma.mk pivot expression in every
  -- arithmetic atom, rather than relying on omega's eta normalization.
  let j : Fin (S.len z.1):=
    ⟨(S.pivots ⟨z.1,z.2⟩).val-S.lo z.1,by omega⟩
  have hj:S.window z.1 j=S.pivots ⟨z.1,z.2⟩:=Fin.ext (by
    change S.lo z.1+((S.pivots ⟨z.1,z.2⟩).val-S.lo z.1)=(S.pivots ⟨z.1,z.2⟩).val
    omega)
  have hread:=S.Uread z.1 z.2 j
  rw [hj,hi] at hread
  exact hread.trans (S.diagonal z.1 z.2)

theorem Utriangular (i j:Fin n) (lt:j.val<i.val) : S.U i j=0 := by
  by_cases h:j∈Set.range (S.window (S.pivots.symm i).1)
  · obtain ⟨v,hv⟩:=h
    let z:=S.pivots.symm i
    have he:S.pivots z=i:=S.pivots.apply_symm_apply i
    have hread:=S.Uread z.1 z.2 v
    rw [he,hv] at hread
    have hv' : S.lo z.1+v.val=j.val:=congrArg Fin.val hv
    exact hread.trans (S.zeroLeft z.1 z.2 v (by rw [hv',he];exact lt))
  · exact S.Uoutside i j h

theorem UpriorOutside (t:Fin T) (v:Fin (S.priorCount t)) (j:Fin n)
    (h:j∉Set.range (S.window t)) : S.U (S.prior t v) j=0 := by
  by_cases hlt:j.val<S.lo t
  · exact S.Utriangular _ _ (lt_of_lt_of_le hlt (S.priorLower t v))
  · apply S.Uoutside
    intro he
    have hj := (S.windowRead _ _).mp he
    have hup:=S.priorUpper t v
    apply h
    apply (S.windowRead t j).mpr
    omega

/-- Literal local input rows for a stage: selected original rows and
previous pivot rows restricted to its own actual contiguous window. -/
def localInput (A:Matrix (Fin m) (Fin n) K) (t:Fin T) :
    Matrix (Fin (S.origCount t)⊕Fin (S.priorCount t)) (Fin (S.len t)) K :=
  fun row j=>Sum.elim (fun i=>A (S.original t i) (S.window t j))
    (fun i=>S.U (S.prior t i) (S.window t j)) row

/-- A verified packed modular product for each actual stage supplies the
whole original banded pivot certificate. No further row elimination
must be performed in the kernel. -/
def certificate (A:Matrix (Fin m) (Fin n) K)
    (outside:∀t v j,j∉Set.range (S.window t)→A (S.original t v) j=0)
    (product:∀t,S.coef t*S.localInput A t=S.localU t) : BandedPivotCertificate A where
  U := S.U
  stage := fun i=>(S.pivots.symm i).1.val
  width := fun i=>S.len (S.pivots.symm i).1
  origCount := fun i=>S.origCount (S.pivots.symm i).1
  priorCount := fun i=>S.priorCount (S.pivots.symm i).1
  window := fun i=>S.window (S.pivots.symm i).1
  original := fun i=>S.original (S.pivots.symm i).1
  earlier := fun i=>S.prior (S.pivots.symm i).1
  earlierStage := fun i j=>S.priorStage (S.pivots.symm i).1 j
  originalCoeff := fun i j=>S.coef (S.pivots.symm i).1 (S.pivots.symm i).2 (.inl j)
  earlierCoeff := fun i j=>S.coef (S.pivots.symm i).1 (S.pivots.symm i).2 (.inr j)
  localEq := by
    intro i j
    let z:=S.pivots.symm i
    have hi:S.pivots z=i:=S.pivots.apply_symm_apply i
    have he:=congrFun (congrFun (product z.1) z.2) j
    change (∑v:Fin (S.origCount z.1)⊕Fin (S.priorCount z.1),S.coef z.1 z.2 v*S.localInput A z.1 v j)=S.localU z.1 z.2 j at he
    rw [Fintype.sum_sum_type] at he
    have hread:=S.Uread z.1 z.2 j
    rw [hi] at hread
    exact hread.trans he.symm
  outsideU := S.Uoutside
  outsideOriginal := fun i v j h=>outside (S.pivots.symm i).1 v j h
  outsideEarlier := fun i v j h=>S.UpriorOutside (S.pivots.symm i).1 v j h
  diagonal := S.Udiag
  triangular := S.Utriangular

/-- Generic stage-product consumer; each prior matrix product proof
may come from exact packed field integer certificates on local windows. -/
theorem injective (A:Matrix (Fin m) (Fin n) K)
    (outside:∀t v j,j∉Set.range (S.window t)→A (S.original t v) j=0)
    (product:∀t,S.coef t*S.localInput A t=S.localU t) : Function.Injective A.mulVec :=
  (S.certificate A outside product).injective

#print axioms windowRead
#print axioms Utriangular
#print axioms UpriorOutside
#print axioms injective
end BandedStageData
end
end FACombo.R5
