import Resonance

namespace ResearchVerification.Friedland.RectH2.GapBound

theorem depth (b s d : ℕ) (hs : 2 ≤ s) (h : Between b s d) :
    2*d+4 ≤ s ∧ 2*b+4*s+2 ≤ 3*s*(s-1) := by
  have h₁ := h.1
  have h₂ := h.2
  have he : (3*d+4)*(s-1)+(3*d+4)=(3*d+1)*s+3*s := by
    calc
      _ = (3*d+4)*(s-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)];ring
  rw [Nat.mul_add,mul_one] at h₁
  have hd : 2*d+4 ≤ s := by omega
  have hh := Nat.mul_le_mul_right (s-1) (show 2*(3*d+4)+4 ≤ 3*s by omega)
  rw [Nat.add_mul,Nat.mul_assoc 2] at hh
  exact ⟨hd,by omega⟩

theorem wider_near (b c : ℕ) (hb : 5 ≤ b) (hs : b < c) (hc : c<2*(b-1))
    (hh : 3*(c-b)*(c-b-1) < 2*b+4*(c-b)+2) :
    BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  apply by_test b c hb (by omega) hc
  by_contra hn
  obtain ⟨d,hd⟩ := only_between b c hb (by omega) hc hn
  exact (Nat.not_lt_of_ge (depth b (c-b) d (by omega) hd).2) hh

theorem disjoint (b s d e : ℕ) (hd : Between b s d) (he : Between b s e) :
    d=e := by
  have f (i j : ℕ) (hi : Between b s i) (hj : Between b s j) (hlt : i<j) : False := by
    have hm := Nat.mul_le_mul (show 3*i+4 ≤ 3*j+1 by omega) (show s-1 ≤ s+1 by omega)
    have h₁ := hi.2
    have h₂ := hj.1
    omega
  exact le_antisymm (le_of_not_gt (f e d he hd)) (le_of_not_gt (f d e hd he))

end ResearchVerification.Friedland.RectH2.GapBound
