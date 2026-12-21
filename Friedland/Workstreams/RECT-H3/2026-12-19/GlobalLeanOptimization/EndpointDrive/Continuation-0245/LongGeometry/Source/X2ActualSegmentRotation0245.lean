import X2SegmentPrefixSupport0245
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-! The actual coordinate shift used for every long-chain block is
a single concrete permutation, with no choice of separate outputs. -/
namespace RectangularH3.X2

def segmentRotation0245 {v w : ℕ} (hw : w < v) : Equiv.Perm (Fin v) :=
  letI : NeZero v := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hw)⟩
  Equiv.addRight (⟨w,hw⟩ : Fin v)

@[simp] theorem segment_rotation_val_0245 {v w : ℕ} (hw : w < v) (i : Fin v) :
    (segmentRotation0245 hw i).val = (i.val+w)%v := rfl

theorem segment_rotation_transports_short_0245 {v w u : ℕ}
    (hw : w < v) (i : Fin v) :
    (segmentRotation0245 hw i).val < u+w ↔ i.val < u ∨ v ≤ i.val+w := by
  rw [segment_rotation_val_0245]
  exact segment_short_prefix_support_0245 i.isLt hw

theorem segment_rotation_transports_long_0245 {v w u : ℕ}
    (hw : w < v) (hu : u<v) (hl : v≤u+w) (i : Fin v) :
    (segmentRotation0245 hw i).val < u+w-v ↔ i.val < u ∧ v ≤ i.val+w := by
  rw [segment_rotation_val_0245]
  exact segment_long_prefix_support_0245 i.isLt hw hu hl

#print axioms segment_rotation_transports_short_0245
#print axioms segment_rotation_transports_long_0245
end RectangularH3.X2
