import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

/-! The actual rotation of V24 §8.41, not a count of dimensions.
Short segments take the union of the prefix and the tail. Long
segments take their intersection. The image is the indicated prefix
with exactly the same original coordinate labels. -/
namespace RectangularH3.X2

theorem segment_short_prefix_support_0245 {v w u i : ℕ}
    (hi : i < v) (hw : w < v) :
    (i+w) % v < u+w ↔ i < u ∨ v ≤ i+w := by
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hw]
  split <;> omega

theorem segment_long_prefix_support_0245 {v w u i : ℕ}
    (hi : i < v) (hw : w < v) (hu : u < v) (hl : v ≤ u+w) :
    (i+w) % v < u+w-v ↔ i < u ∧ v ≤ i+w := by
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hw]
  split <;> omega

theorem segment_residue_step_0245 {v w u j : ℕ}
    (hu : u = (j*w)%v) (hw : w < v) :
    ((j+1)*w)%v = if u+w < v then u+w else u+w-v := by
  have hv : 0 < v := Nat.zero_lt_of_lt hw
  have huv : u < v := by rw [hu]; exact Nat.mod_lt _ hv
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mod_eq_ite,← hu,Nat.mod_eq_of_lt hw]
  split <;> split <;> omega

#print axioms segment_short_prefix_support_0245
#print axioms segment_long_prefix_support_0245
#print axioms segment_residue_step_0245
end RectangularH3.X2
