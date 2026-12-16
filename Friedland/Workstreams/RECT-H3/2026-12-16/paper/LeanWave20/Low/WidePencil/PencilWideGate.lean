import PencilWideBudget
import MatchingCovers

namespace RectangularH3.ShortPencil.Wide

/-- Constant-size arithmetic gate on a budget per two-plane slice. -/
def slots (a c r : ℕ) := min a (r / (c/2))

def Gate (a b c r : ℕ) : Prop :=
  a≤b ∧ 2≤c ∧ c%2=0 ∧ 3≤slots a c r ∧ 2*(a*b)≤2*r+slots a c r*L a b

def Certified (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate a b c r ∨ Gate a c b r ∨ Gate b c a r

instance (a b c r : ℕ) : Decidable (Gate a b c r) := by
  unfold Gate
  infer_instance

instance (a b c : ℕ) : Decidable (Certified a b c) := by
  unfold Certified
  infer_instance

theorem gate_iff {a b c r : ℕ} :
    Gate a b c r ↔ a≤b ∧ 2≤c ∧ c%2=0 ∧ ∃ t, 3≤t ∧ t≤a ∧
      c/2*t≤r ∧ 2*(a*b)≤2*r+t*L a b := by
  constructor
  · rintro ⟨hab,hc,he,h3,hB⟩
    refine ⟨hab,hc,he,slots a c r,h3,min_le_left _ _,?_,hB⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<c/2)).mp (min_le_right _ _)
  · rintro ⟨hab,hc,he,t,h3,ha,hmark,hB⟩
    have ht : t≤slots a c r := le_min ha
      ((Nat.le_div_iff_mul_le (by omega : 0<c/2)).mpr (by rwa [Nat.mul_comm]))
    exact ⟨hab,hc,he,h3.trans ht,hB.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ht) _)⟩

theorem grid_gate {a b c r : ℕ} (h : Gate a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,he,t,h3,ha,hmark,hB⟩ := gate_iff.mp h
  have ht := grid_budget (by omega : 0<c/2) h3 ha hab hmark hB
  rwa [show 2*(c/2)=c by omega] at ht

theorem certified_grid {a b c : ℕ} (h : Certified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact grid_gate h
  · exact Boundary.Matching.swap_last (grid_gate h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (grid_gate h))

theorem first_seed : Certified 13 13 14 := by decide

#print axioms gate_iff
#print axioms certified_grid
#print axioms first_seed
end RectangularH3.ShortPencil.Wide
