import HigherActualT0SlotPlacement1331Light1828
import HigherActualZeroScalarRecordLight1828

namespace RectangularH3.LowDeficit

theorem higher_zero_assign_physical_slot1331 {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) (y : Fin k) (r : Fin p) :
    higherZeroAssign hp hk cap m ((m y).succAbove r) y =
      some (higherT0PhysicalSlot1331 hp hk cap (.inl (r,y))).1 := by
  simp only [higherZeroAssign, finSuccEquiv'_succAbove, Option.map_some]
  rfl

theorem higher_zero_basis_physical_slot1331 {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) (y : Fin k) (r : Fin p)
    (i : Fin (p+1) ⊕ Fin (a-(p+1))) (z : Fin k) :
    higherZeroScalarBasis (K := ℂ) (higherZeroAssign hp hk cap m)
       (.inl ((m y).succAbove r), y) (i,z) =
      ((if i=.inl ((m y).succAbove r) then 1 else 0) +
        (if i=.inr (higherT0PhysicalSlot1331 hp hk cap (.inl (r,y))).1 then 1 else 0)) *
        (if z=y then 1 else 0) := by
  classical
  rw [higher_zero_basis_base]
  rw [higher_zero_assign_physical_slot1331]
  simp [eq_comm]

#print axioms higher_zero_basis_physical_slot1331
end RectangularH3.LowDeficit
