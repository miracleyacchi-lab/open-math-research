import HigherZeroScalarBasisLight1828
import HigherReserveActualSlotsLight1828
import Mathlib.Data.Complex.Basic

namespace RectangularH3.LowDeficit
open Module

/-- Exact spare row chosen from the accepted allocation for each of the
unmarked base scalar cells. The fixed marks deliberately map to none. -/
def higherZeroAssign {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) :
    Fin (p+1) → Fin k → Option (Fin (a-(p+1))) :=
  fun i y => (finSuccEquiv' (m y) i).map fun r =>
    (higherExtraRowSlot (a:=a) (p:=p+1) (k:=k) (t:=0) (T:=T)
      (Nat.succ_pos p) hp hk (Nat.zero_le _) (by simpa only [Nat.sub_zero] using cap)
      (Fin.cast (by simp) (finProdFinEquiv (r,y)))).1

/-- The t=0 HIGHER scalar kernel is the whole scalar matrix space.
The reported basis retains the original diagonal marks literally and
normalizes every other product on the assigned actual spare row. -/
theorem higher_zero_actual_scalar_record {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) :
    let S := Fin (a-(p+1))
    let A := Fin (p+1)
    let Y := Fin k
    ∃ B : Basis ((A ⊕ S) × Y) ℂ ((A ⊕ S) × Y → ℂ),
      (∀ y i z, B (.inl (m y),y) (i,z) =
        (if i=.inl (m y) then 1 else 0) * (if z=y then 1 else 0)) ∧
      (∀ y (r : Fin p), ∃ s : S, ∀ i z,
        B (.inl ((m y).succAbove r),y) (i,z) =
          ((if i=.inl ((m y).succAbove r) then 1 else 0) +
            (if i=.inr s then 1 else 0)) * (if z=y then 1 else 0)) ∧
      (∀ s y i z, B (.inr s,y) (i,z) =
        (if i=.inr s then 1 else 0) * (if z=y then 1 else 0)) := by
  dsimp only
  let ass := higherZeroAssign hp hk cap m
  refine ⟨higherZeroScalarBasis ass,?_,?_,?_⟩
  · intro y i z
    rw [higher_zero_basis_base]
    have he : ass (m y) y = none := by simp [ass,higherZeroAssign]
    simp [he]
  · intro y r
    let s : Fin (a-(p+1)) :=
      (higherExtraRowSlot (a:=a) (p:=p+1) (k:=k) (t:=0) (T:=T)
        (Nat.succ_pos p) hp hk (Nat.zero_le _) (by simpa only [Nat.sub_zero] using cap)
        (Fin.cast (by simp) (finProdFinEquiv (r,y)))).1
    refine ⟨s, fun i z => ?_⟩
    rw [higher_zero_basis_base]
    have he : ass ((m y).succAbove r) y = some s := by
      simp only [ass,higherZeroAssign,finSuccEquiv'_succAbove,Option.map_some,s]
    simp [he,eq_comm]
  · exact higher_zero_basis_spare ass

#print axioms higher_zero_actual_scalar_record
end RectangularH3.LowDeficit
