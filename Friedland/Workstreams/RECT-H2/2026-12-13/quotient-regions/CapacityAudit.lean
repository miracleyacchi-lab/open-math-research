import CapacityWidth
open ResearchVerification.Friedland.RectH2.GapBound
#print axioms depth_parity
#print axioms obstructions
#print axioms obstruction_bound
#print axioms wide
#print axioms even_obstruction
#print axioms wide_even
#check wide_even
#print axioms iff_left
#check wide
#check iff_left
#print Left

namespace ResearchVerification.Friedland.RectH2.GapBound
def quotient (b s : ℕ) := (b-s)/(3*s)

theorem found (b s d : ℕ) (hs : 2 ≤ s) (h : Between b s d) :
    quotient b s=d := by
  have h₁ := h.1
  have h₂ := h.2
  have h₃ := Nat.mul_le_mul_left (3*d+4) (Nat.sub_le s 1)
  have hl : s ≤ b := by nlinarith only [h₁,Nat.zero_le (d*s),Nat.zero_le d]
  have he : b-s+s=b := Nat.sub_add_cancel hl
  unfold quotient
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3*s)]
    nlinarith only [h₂,h₃,he]
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 3*s)]
    nlinarith only [h₁,he,Nat.zero_le d]

theorem by_dimensions (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (h : let s:=c-b
         let d:=quotient b s
         ¬(Between b s d ∧ 4*d+5 ≤ s ∧ (s%2=0 → 6*d+6 ≤ s))) :
    BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  apply by_test b c hb (by omega) hc
  by_contra hn
  obtain ⟨d,hd,hu⟩ := obstructions b c hb (by omega) hc hn
  change ¬(Between b (c-b) (quotient b (c-b)) ∧ 4*quotient b (c-b)+5 ≤ c-b ∧
    ((c-b)%2=0 → 6*quotient b (c-b)+6 ≤ c-b)) at h
  rw [found b (c-b) d (by omega) hd] at h
  exact h ⟨hd,hu⟩

#print axioms found
#print axioms by_dimensions
#check by_dimensions
end ResearchVerification.Friedland.RectH2.GapBound
