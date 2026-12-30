import FAR5BandedStageAssemblyV32039
import Mathlib.Data.Fin.Tuple.Basic

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {m n T : ℕ}
namespace BandedStageData
variable (S:BandedStageData (K:=K) (m:=m) (n:=n) (T:=T))

/-- Direct literal zero-extension read of an earlier actual pivot row
at any original column. This is exactly the stored previous pivot,
not an arbitrary row chosen from its span. -/
def pivotRead (i j:Fin n) : K :=
  let z:=S.pivots.symm i
  if h:S.lo z.1≤j.val ∧ j.val<S.lo z.1+S.len z.1 then
    S.localU z.1 z.2 ⟨j.val-S.lo z.1,by omega⟩
  else 0

theorem pivotRead_eq (i j:Fin n) : S.pivotRead i j=S.U i j := by
  let z:=S.pivots.symm i
  change (if h:S.lo z.1≤j.val ∧ j.val<S.lo z.1+S.len z.1 then
    S.localU z.1 z.2 ⟨j.val-S.lo z.1,by omega⟩ else 0)=_
  by_cases h:S.lo z.1≤j.val ∧ j.val<S.lo z.1+S.len z.1
  · rw [dif_pos h]
    let v : Fin (S.len z.1):=⟨j.val-S.lo z.1,by omega⟩
    have e:S.window z.1 v=j:=Fin.ext (by
      change S.lo z.1+(j.val-S.lo z.1)=j.val
      omega)
    have hU:=S.Uread z.1 z.2 v
    have hi:S.pivots z=i:=S.pivots.apply_symm_apply i
    rw [hi,e] at hU
    exact hU.symm
  · rw [dif_neg h]
    have hn:j∉Set.range (S.window z.1) := fun he=>h ((S.windowRead z.1 j).mp he)
    exact (S.Uoutside i j hn).symm

/-- Original selected pivot proof factors in ordinary flattened
integer row order. Raw original rows precede actual earlier pivots. -/
def inputEquiv (t:Fin T) : Fin (S.origCount t)⊕Fin (S.priorCount t)≃Fin (S.origCount t+S.priorCount t) :=
  finSumFinEquiv

def packedCoef (t:Fin T) :
    Matrix (Fin (S.newCount t)) (Fin (S.origCount t+S.priorCount t)) K :=
  (S.coef t).submatrix id (S.inputEquiv t).symm

def packedInput (t:Fin T) (raw:Matrix (Fin (S.origCount t)) (Fin (S.len t)) K) :
    Matrix (Fin (S.origCount t+S.priorCount t)) (Fin (S.len t)) K :=
  fun i j=>Sum.elim (fun u=>raw u j)
    (fun v=>S.pivotRead (S.prior t v) (S.window t j)) ((S.inputEquiv t).symm i)

theorem packedInput_eq (A:Matrix (Fin m) (Fin n) K) (t:Fin T)
    (raw:Matrix (Fin (S.origCount t)) (Fin (S.len t)) K)
    (hraw:∀i j,raw i j=A (S.original t i) (S.window t j)) :
    S.packedInput t raw=(S.localInput A t).submatrix (S.inputEquiv t).symm id := by
  ext i j
  change Sum.elim (fun u=>raw u j)
      (fun v=>S.pivotRead (S.prior t v) (S.window t j)) ((S.inputEquiv t).symm i) =
    Sum.elim (fun u=>A (S.original t u) (S.window t j))
      (fun v=>S.U (S.prior t v) (S.window t j)) ((S.inputEquiv t).symm i)
  cases h:(S.inputEquiv t).symm i with
  | inl u => exact hraw u j
  | inr v => exact S.pivotRead_eq (S.prior t v) (S.window t j)

/-- Checked one flattened rectangular product is the same exact
actual band stage product. Neither unknown rank nor arbitrary
previous-column independence is assumed. -/
theorem product_of_packed (A:Matrix (Fin m) (Fin n) K) (t:Fin T)
    (raw:Matrix (Fin (S.origCount t)) (Fin (S.len t)) K)
    (hraw:∀i j,raw i j=A (S.original t i) (S.window t j))
    (test:(S.packedCoef t)*(S.packedInput t raw)=S.localU t) :
    S.coef t*S.localInput A t=S.localU t := by
  rw [S.packedInput_eq A t raw hraw] at test
  ext i j
  have he:=congrFun (congrFun test i) j
  change (∑z:Fin (S.origCount t+S.priorCount t),
    S.coef t i ((S.inputEquiv t).symm z)*S.localInput A t ((S.inputEquiv t).symm z) j)=
      S.localU t i j at he
  have hsum:=Equiv.sum_comp (S.inputEquiv t).symm
    (fun z:Fin (S.origCount t)⊕Fin (S.priorCount t)=>S.coef t i z*S.localInput A t z j)
  change (∑z:Fin (S.origCount t)⊕Fin (S.priorCount t),S.coef t i z*S.localInput A t z j)=S.localU t i j
  exact hsum.symm.trans he

#print axioms pivotRead_eq
#print axioms packedInput_eq
#print axioms product_of_packed
end BandedStageData
end
end FACombo.R5
