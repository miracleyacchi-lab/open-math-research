import DirectedEntry27

namespace RectangularH3.ShortPencil.Steiner.Directed

def cap (a c r : ℕ) := min a (3*r/c)
def choice (a c r : ℕ) := 3*((cap a c r-1)/3)+1
def Gate (a b c r : ℕ) : Prop :=
  a≤b ∧ 2≤c ∧ 4≤cap a c r ∧ 3*(a*b)≤3*r+choice a c r*L a b
def Certified (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate a b c r ∨ Gate a c b r ∨ Gate b c a r

instance (a b c r : ℕ) : Decidable (Gate a b c r) := by unfold Gate; infer_instance
instance (a b c : ℕ) : Decidable (Certified a b c) := by unfold Certified; infer_instance

theorem gate_iff {a b c r : ℕ} :
    Gate a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, 4≤q ∧ q%3=1 ∧ q≤a ∧
      3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r := by
  constructor
  · rintro ⟨hab,hc,hcap,hcost⟩
    have hq : choice a c r≤cap a c r := by unfold choice; omega
    unfold cap at hq
    refine ⟨hab,hc,choice a c r,by unfold choice; omega,by unfold choice; omega,
      hq.trans (min_le_left _ _),hcost,?_⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp (hq.trans (min_le_right _ _))
  · rintro ⟨hab,hc,q,hq,hmod,hqa,hcost,hmark⟩
    have hcap : q≤cap a c r := by
      apply le_min hqa
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    have hle : q≤choice a c r := by unfold choice; omega
    exact ⟨hab,hc,hq.trans hcap,hcost.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)⟩

theorem gate_grid {a b c r : ℕ} (h : Gate a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,hq,hmod,hqa,hcost,hmark⟩ := gate_iff.mp h
  exact one_mod_three_grid hab (by omega) hmod hq hqa hcost hmark

theorem certified_grid {a b c : ℕ} (h : Certified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact gate_grid h
  · exact Boundary.Matching.swap_last (gate_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (gate_grid h))

#print axioms gate_iff
#print axioms certified_grid
end RectangularH3.ShortPencil.Steiner.Directed
