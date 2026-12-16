import SingleGate30
import FourMix30

namespace RectangularH3.ShortPencil.Steiner.Directed

def choice30 (a b c r : ℕ) :=
  let q := cap a c r
  if Ready30 a b c q r then q else q-1

def Gate30 (a b c r : ℕ) : Prop :=
  a≤b ∧ 2≤c ∧ 4≤cap a c r ∧ 3*(a*b)≤3*r+choice30 a b c r*L a b

def Combined30 (a b c r : ℕ) := Gate30 a b c r ∨ Mix30 a b c r

def Certified30 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Combined30 a b c r ∨ Combined30 a c b r ∨ Combined30 b c a r

instance (a b c r : ℕ) : Decidable (Gate30 a b c r) := by unfold Gate30; infer_instance
instance (a b c r : ℕ) : Decidable (Combined30 a b c r) := by unfold Combined30; infer_instance
instance (a b c : ℕ) : Decidable (Certified30 a b c) := by unfold Certified30; infer_instance

theorem gate_iff30 {a b c r : ℕ} :
    Gate30 a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, 4≤q ∧ q≤a ∧ 3*(a*b)≤3*r+q*L a b ∧
      c*q≤3*r ∧ Ready30 a b c q r := by
  constructor
  · rintro ⟨hab,hc,hcap,hco⟩
    have hq : choice30 a b c r≤cap a c r := by unfold choice30; dsimp; split <;> omega
    have hA : choice30 a b c r≤a := hq.trans (min_le_left _ _)
    have hR : choice30 a b c r≤3*r/c := hq.trans (min_le_right _ _)
    refine ⟨hab,hc,choice30 a b c r,?_,hA,hco,?_,?_⟩
    · unfold choice30
      dsimp
      split
      · exact hcap
      · rename_i h
        unfold Ready30 Ready29 at h
        omega
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp hR
    · unfold choice30
      dsimp
      split
      · assumption
      · rename_i h
        unfold Ready30 Ready29 at h
        exact .inl (.inl (by omega))
  · rintro ⟨hab,hc,q,hq,hqa,hco,hm,hready⟩
    have hcap : q≤cap a c r := by
      apply le_min hqa
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    have hl : q≤choice30 a b c r := by
      unfold choice30
      dsimp
      split
      · exact hcap
      · rename_i h
        have hne : q ≠ cap a c r := by intro e; exact h (e ▸ hready)
        omega
    exact ⟨hab,hc,hq.trans hcap,hco.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩

theorem gate_grid30 {a b c r : ℕ} (h : Gate30 a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,hq,hqa,he,hr,hready⟩ := gate_iff30.mp h
  exact all_residues_grid30 hab (by omega) hq hqa he hr hready

theorem combined_grid30 {a b c r : ℕ} (h : Combined30 a b c r) : GridSpan a b c r :=
  h.elim gate_grid30 mix_grid30

theorem certified_grid30 {a b c : ℕ} (h : Certified30 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact combined_grid30 h
  · exact Boundary.Matching.swap_last (combined_grid30 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (combined_grid30 h))

theorem certified30_of_certified29 {a b c : ℕ} (h : Certified29 a b c) : Certified30 a b c := by
  have H {a b c r : ℕ} (h : Gate29 a b c r) : Combined30 a b c r := by
    obtain ⟨hab,hc,q,hq,hqa,he,hr,hready⟩ := gate_iff29.mp h
    exact .inl (gate_iff30.mpr ⟨hab,hc,q,hq,hqa,he,hr,.inl hready⟩)
  rcases h with h|h|h
  · exact .inl (H h)
  · exact .inr (.inl (H h))
  · exact .inr (.inr (H h))

#print axioms gate_iff30
#print axioms certified_grid30
#print axioms certified30_of_certified29
end RectangularH3.ShortPencil.Steiner.Directed
