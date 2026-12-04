import Mathlib

/-! Arithmetic pieces of the adaptive dyadic alphabet bound. The forest
and finite-cutoff arguments are paper proofs, not declarations below. -/
namespace ResearchVerification.Erdos1052AdaptiveAlphabet

theorem edge_one (r s : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (hs : 1 ≤ s ∧ s ≤ 3)
    (he : s = (2*r+4)%5) : (r=1 ∧ s=1) ∨ (r=2 ∧ s=3) := by
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with h | h | h
  · subst r
    norm_num at he
    exact Or.inl ⟨rfl, he⟩
  · subst r
    norm_num at he
    exact Or.inr ⟨rfl, he⟩
  · subst r
    norm_num at he
    omega

theorem edge_three (r s : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (hs : 1 ≤ s ∧ s ≤ 3)
    (he : s = (3*r+4)%5) : (r=1 ∧ s=2) ∨ (r=3 ∧ s=3) := by
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with h | h | h
  · subst r
    norm_num at he
    exact Or.inl ⟨rfl, he⟩
  · subst r
    norm_num at he
    omega
  · subst r
    norm_num at he
    exact Or.inr ⟨rfl, he⟩

theorem residue_monotone (r s : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (hs : 1 ≤ s ∧ s ≤ 3)
    (he : s = (2*r+4)%5 ∨ s = (3*r+4)%5) : r ≤ s := by
  rcases he with h | h
  · have hh := edge_one r s hr hs h
    omega
  · have hh := edge_three r s hr hs h
    omega

theorem no_two_loop_choices (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3)
    (h : r = (2*r+4)%5) : r ≠ (3*r+4)%5 := by
  omega

theorem event_count (k s l b exc w : ℕ) (hs : s ≤ k+4) (hl : l ≤ k+6)
    (hb : b ≤ l) (he : exc ≤ s+2+b) (hw : w ≤ 2) :
    exc+w ≤ 2*k+14 := by
  omega

theorem cutoff_gap (l d q : ℚ) (hl : 1 ≤ l) (hd : 0 < d) (hq : 0 < q) :
    8*l/(64*l*d*q) + 6/(64*l*d*q) < 1/(d*q) := by
  have hp : 0 < 64*l*d*q := by positivity
  rw [← add_div]
  apply (div_lt_iff₀ hp).2
  have hcancel : (1/(d*q))*(64*l*d*q) = 64*l := by
    field_simp [ne_of_gt hd, ne_of_gt hq]
  rw [hcancel]
  linarith

end ResearchVerification.Erdos1052AdaptiveAlphabet

#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.edge_one
#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.edge_three
#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.residue_monotone
#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.no_two_loop_choices
#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.event_count
#print axioms ResearchVerification.Erdos1052AdaptiveAlphabet.cutoff_gap
