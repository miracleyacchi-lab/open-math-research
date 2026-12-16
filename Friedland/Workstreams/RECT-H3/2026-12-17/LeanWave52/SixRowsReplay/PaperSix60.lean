import KitGrid57

/-! SIX (770ee673...), PROOF §3.  The proof uses a ceiling fence, not a
    loop over b < 4320.  Only the three widths below six_seam need
    explicit choices of the three block sizes and transfer counts. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
variable {b c : ℕ}

theorem six_fence (hc : 2*b≤c) (he : 2*b+2≤deficit 6 b c) :
    c≤2*b+4 ∧ deficit 6 b c≤2*b+5 := by
  have hr : 6*b*c ≤ (b+c+4)*expected 6 b c := by
    unfold expected
    rw [show 6+b+c-2=b+c+4 by omega]
    exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<b+c+4)).mp le_rfl
  unfold deficit at *
  constructor
  · by_contra! h
    have h₁ : expected 6 b c+2≤4*b := by omega
    have h₂ : 2*b+5≤c := by omega
    nlinarith only [hr,Nat.mul_le_mul_left (b+c+4) h₁,Nat.mul_le_mul_left (2*b+2) h₂]
  · by_contra! h
    have h₁ : expected 6 b c+6≤4*b := by omega
    nlinarith only [hr,Nat.mul_le_mul_left (b+c+4) h₁,Nat.mul_le_mul_left (2*b+6) hc]

set_option maxHeartbeats 500000 in
theorem six_initial (hb : 31≤b) (hB : b≤33) (hc : 2*b≤c) (hC : c≤2*b+4) :
    GridSpan 6 b c (expected 6 b c) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hc
  have hu : u≤4 := by omega
  have B : b=31 ∨ b=32 ∨ b=33 := by omega
  have U : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 := by omega
  rcases B with rfl|rfl|rfl <;> rcases U with rfl|rfl|rfl|rfl|rfl
  · have q : Relaxed 31 62 39 23 8 23 22 9 40 22 2 3 := by
      constructor <;> decide
    exact relaxed_grid q
  · exact six_balanced (by decide) (by decide) (by decide) ⟨40,by decide⟩
  · have q : Relaxed 31 64 40 22 9 24 22 9 40 24 1 0 := by
      constructor <;> decide
    exact relaxed_grid q
  · have q : Relaxed 31 65 40 22 9 25 22 9 40 25 3 1 := by
      constructor <;> decide
    exact relaxed_grid q
  · have q : Relaxed 31 66 40 22 9 26 21 10 41 25 1 1 := by
      constructor <;> decide
    exact relaxed_grid q
  · exact six_balanced (by decide) (by decide) (by decide) ⟨41,by decide⟩
  · have q : Relaxed 32 65 41 23 9 24 23 9 41 24 2 0 := by
      constructor <;> decide
    exact relaxed_grid q
  · exact Orbit.six_unequal (m:=41) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · have q : Relaxed 32 67 41 23 9 26 22 10 42 25 2 3 := by
      constructor <;> decide
    exact relaxed_grid q
  · exact six_balanced (by decide) (by decide) (by decide) ⟨42,by decide⟩
  · have q : Relaxed 33 66 42 24 9 24 24 9 42 24 3 1 := by
      constructor <;> decide
    exact relaxed_grid q
  · have q : Relaxed 33 67 42 24 9 25 23 10 43 24 1 1 := by
      constructor <;> decide
    exact relaxed_grid q
  · exact six_balanced (by decide) (by decide) (by decide) ⟨43,by decide⟩
  · exact six_balanced (by decide) (by decide) (by decide) ⟨43,by decide⟩
  · have q : Relaxed 33 70 43 23 10 27 23 10 43 27 2 0 := by
      constructor <;> decide
    exact relaxed_grid q

/-- All of branch 3, including the finite regime and its junction. -/
theorem six_upper (hs : Strict 6 b c) (hb : 31≤b)
    (hc : 2*b≤c) (he : 2*b+2≤deficit 6 b c) :
    GridSpan 6 b c (expected 6 b c) := by
  obtain ⟨hC,hE⟩ := six_fence hc he
  rcases le_or_gt b 33 with hB|hB
  · exact six_initial hb hB hc hC
  exact six_seam hs (by omega) (by omega) (by unfold L;omega)

/-- The same branch through both adjacent seams used in branch 2. -/
theorem six_upper_inclusive (hs : Strict 6 b c) (hb : 31≤b)
    (hc : 2*b≤c) (he : 2*b≤deficit 6 b c) :
    GridSpan 6 b c (expected 6 b c) := by
  by_cases h₂ : 2*b+2≤deficit 6 b c
  · exact six_upper hs hb hc h₂
  by_cases h₁ : deficit 6 b c=2*b+1
  · exact six_one hs (by omega) h₁
  unfold deficit at *
  exact Wide29.integral_middle hs ⟨4,by omega⟩

#print axioms six_fence
#print axioms six_initial
#print axioms six_upper
#print axioms six_upper_inclusive
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
