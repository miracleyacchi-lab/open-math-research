import CoupledGrid27
import FanTopMinus26
import BlockBand26

namespace RectangularH3.OneSided.Many.Fan.Coupled

/-- All three highest residues, at every width in the exact 2b+m regime.
Also the older small-remainder and fixed-gap routes, without weakening
their independent hypotheses. -/
def Band27 (m b : ℕ) : Prop :=
  TailActual.Skip.Band m b ∨
    (2≤m ∧ m≤b%(m+2)+1 ∧ m*(m+4)<2*b+m+4)

theorem band_grid (b m : ℕ) (hs : Strict 4 b (b+m+2)) (g : Band27 m b) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  rcases g with h | ⟨hm,hr,hc⟩
  · exact TailActual.Skip.band_grid b m hs h
  have ht := Nat.mod_lt b (by omega : 0<m+2)
  by_cases h : b%(m+2)=m
  · exact Odd.second_top_complete b m hm h hc
  by_cases h' : 3≤m ∧ b%(m+2)=m-1
  · exact third_top_complete b m h'.1 h'.2 hc
  apply TailActual.Skip.band_grid b m hs
  unfold TailActual.Skip.Band
  omega

theorem top_three (b m : ℕ) (hs : Strict 4 b (b+m+2))
    (hm : 2≤m) (hr : m≤b%(m+2)+1) (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) :=
  band_grid b m hs (Or.inr ⟨hm,hr,hc⟩)

theorem top_three_rank (b m : ℕ) (hs : Strict 4 b (b+m+2))
    (hm : 2≤m) (hr : m≤b%(m+2)+1) (hc : expected 4 b (b+m+2) = 2*b+m) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) :=
  top_three b m hs hm hr ((long_rank_iff b m hs.ordered₁).mp hc)

/-- The six extreme remainders as a test on the original variables. -/
theorem six_extreme (b c : ℕ) (hs : Strict 4 b c)
    (hgap : b+4≤c) (hb : (c-b)*(c-b-1)<2*b+6)
    (hr : b%(c-b)≤2 ∨ c-b≤b%(c-b)+3) :
    GridSpan 4 b c (expected 4 b c) := by
  let m := c-b-2
  have hm : 2≤m := by unfold m;omega
  have hd : c-b=m+2 := by unfold m;omega
  rw [hd] at hb hr
  rw [show m+2-1=m+1 by omega] at hb
  have hc : m*(m+4)<2*b+m+4 := by nlinarith
  have he : c=b+m+2 := by omega
  rw [he] at hs ⊢
  refine band_grid b m hs ?_
  rcases hr with h|h
  · exact Or.inl ⟨hm,Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h,hc⟩)))⟩
  · exact Or.inr ⟨hm,by omega,hc⟩

#print axioms six_extreme
#print axioms band_grid
#print axioms top_three
#print axioms top_three_rank
end RectangularH3.OneSided.Many.Fan.Coupled
