import BlockThird26
import FifthGapFull25
import FourthGapAll
import OneTailExact
import ManyTailExact
import A4ManyExact

namespace RectangularH3.OneSided.Many.TailActual.Skip

/-- Uniform third residue; no critical-rank hypothesis, parity or
minimum-gap hypothesis. n=m−2 and n=m−1 are both included. -/
theorem third_band (b m : ℕ) (hs : Strict 4 b (b+m+2)) (hr : b%(m+2)=3)
    (hw : m ≤ b/(m+2)+2) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have hb := hs.ordered₁
  have hm : 2≤m := by have := Nat.mod_lt b (by omega : 0<m+2); omega
  have he := Nat.mod_add_div b (m+2)
  have hpos : 0<b/(m+2) := by
    by_contra! hz
    rw [show b/(m+2)=0 from by omega,mul_zero] at he
    omega
  by_cases h3 : m=3
  · subst m; exact Unary.third_gap_all hs
  · exact exact_third_grid b m hm hr (by omega) hw

private theorem budget {m b : ℕ} (hm : 5≤m) (hw : m ≤ b/(m+2)+2) :
    m*(m+4)<2*b+m+4 := by
  have hmul := Nat.mul_le_mul_left (m+2) hw
  have hdiv := Nat.mul_div_le b (m+2)
  nlinarith [Nat.mul_le_mul_left m hm]

/-- Fifth gap, previous uniform gaps and broad residues in one selector.
The top residue and offsets 0,1,2 also retain their older sharp criterion. -/
def Band (m b : ℕ) : Prop :=
  2≤m ∧ (m=3 ∨ m=4 ∨ m=5 ∨
    (b%(m+2)=3 ∧ m ≤ b/(m+2)+2) ∨
    ((b%(m+2)≤2 ∨ b%(m+2)=m+1) ∧ m*(m+4)<2*b+m+4))

theorem band_grid (b m : ℕ) (hs : Strict 4 b (b+m+2)) (hw : Band m b) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have hb := hs.ordered₁
  rcases hw with ⟨hm,rfl|rfl|rfl|⟨hr,hw⟩|⟨hr,hc⟩⟩
  · exact Unary.third_gap_all hs
  · exact TailPlus.Fourth.fourth_gap_all hs
  · exact Fifth.fifth_gap_all hs
  · exact third_band b m hs hr hw
  · rcases hr with hr|hr
    · have he := Nat.mod_add_div b (m+2)
      have hr' : b%(m+2)=0 ∨ b%(m+2)=1 ∨ b%(m+2)=2 := by omega
      rcases hr' with e|e|e
      · exact long_gap b m hb (by omega) ⟨b/(m+2),by omega⟩ hc
      · exact Unary.long_gap_offset_one b m hb (by omega) ⟨b/(m+2),by omega⟩ hc
      · exact Offset.long_gap_offset_two b m hb (by omega) ⟨b/(m+2),by omega⟩ hc
    · exact top_residue_complete b m hm hr hc

theorem low_or_top (b m : ℕ) (hs : Strict 4 b (b+m+2)) (hm : 2≤m)
    (hw : m ≤ b/(m+2)+2) (hr : b%(m+2)≤3 ∨ b%(m+2)=m+1) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have hb := hs.ordered₁
  apply band_grid b m hs
  have hc : m=3 ∨ m=4 ∨ m*(m+4)<2*b+m+4 := by
    by_cases h : 5≤m
    · exact Or.inr (Or.inr (budget h hw))
    · have h : m=2 ∨ m=3 ∨ m=4 := by omega
      rcases h with rfl|rfl|rfl <;> omega
  exact ⟨hm,by omega⟩

#print axioms third_band
#print axioms band_grid
#print axioms low_or_top
end RectangularH3.OneSided.Many.TailActual.Skip
