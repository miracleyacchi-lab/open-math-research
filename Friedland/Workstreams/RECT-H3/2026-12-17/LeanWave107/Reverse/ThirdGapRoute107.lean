import ThirdGapOnlyFiveSeven106
import ThirdFiveGapComplete106
import SevenAllGapThree107
import ThirdCanonicalFive106

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Two residual sets at the *third gap only*. There are no residuals on
rows 4 to 8; the fifth layer is discharged even when it is thin. -/
def ThirdTail107 (a b : Nat) : Prop :=
  (¬a ∣ expected a b (a+b+1)) ∧
  ((∃ s, 6≤s ∧ s<a ∧
    s*(a+b-2-s+1)≤a*b-expected a b (a+b+1) ∧
    a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s) ∧
    a*b-expected a b (a+b+1)≤s*(a+b-2) ∧
    2*s+1≤a ∧ a+1≤4*s ∧ (a-2*s)*b+2≤s*(2*a-1) ∧ b+2≤4*s*s+s) ∨
  (¬ThirdFourFixture105 a b ∧
    (5≤a → 17≤b → expected a b (a+b+1)≠(a*(2*b+3)) ⌈/⌉ 4) ∧
    ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
    (25≤a ∧ a<116 ∧ b<696))))

theorem third_gap_except_tail107 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (tail : ThirdTail107 a b → GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_grid_only_five_seven106 ha hab
  · intro _ hs
    rcases hs with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact third_gap_five_grid106 hab
    · exact third_gap_seven_all107 hab
  · intro hd s h5 hs hlo hhi hE h₁ h₂ h₃ h₄
    rcases Nat.eq_or_lt_of_le h5 with rfl | h6
    · exact third_gap_canonical_five_grid106 ha hab hlo hE hs
    exact tail ⟨hd, Or.inl ⟨s,h6,hs,hlo,hhi,hE,h₁,h₂,h₃,h₄⟩⟩
  · intro hd nf hf hf'
    exact tail ⟨hd, Or.inr ⟨nf,hf,hf'⟩⟩

theorem third_tail_first107 {a b : Nat} (h : ThirdTail107 a b) : 9 ≤ a := by
  rcases h with ⟨_,⟨s,hs,_,_,_,_,h,_,_,_⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩⟩⟩ <;> omega

theorem third_gap_four_to_eight107 {a b : Nat} (ha : 4 ≤ a) (ha' : a ≤ 8) (hab : a ≤ b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_except_tail107 ha hab (fun h => by have := third_tail_first107 h; omega)

#print axioms third_gap_except_tail107
#print axioms third_gap_four_to_eight107
end RectangularH3.EarlyTransport46
