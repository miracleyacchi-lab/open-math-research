import Wave17WideFinal
import AxisSplitWidth
import A4ManyExact
import MidSplitExtra

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

def SplitOneCovered (a b c : ℕ) : Prop :=
  ∃ d q s j : ℕ, deficit a b c=L a b+d ∧ 3≤d ∧ 3≤q ∧
    2≤s ∧ s≤q+1 ∧ d=j*s ∧ L a b=d*q+s ∧ j*(q+1)+d.choose s≤expected a b c

def WidthCovered (a b c : ℕ) : Prop :=
  ∃ d q g h : ℕ, deficit a b c=L a b+d ∧ 2≤g ∧ 2≤h ∧ d=g*h ∧
    L a b=d*q+g ∧ h+2≤q ∧ g≤q+1

def TwoCovered (a b c : ℕ) : Prop :=
  ∃ d q h : ℕ, deficit a b c=L a b+d ∧ 2≤h ∧ d=2*h ∧ L a b=d*q+2 ∧ 3≤q ∧ h+3≤a

def FourManyCovered (a b c : ℕ) : Prop :=
  ∃ m : ℕ, a=4 ∧ c=b+m+2 ∧ 0<m ∧ (m+2)∣b ∧ m*(m+4)<2*b+m+4

def NewCover (a b c : ℕ) : Prop :=
  SplitOneCovered a b c ∨ WidthCovered a b c ∨ TwoCovered a b c ∨
    FourManyCovered a b c ∨ Packet.Split.Keys a b c ∨ Packet.Split.MoreKeys a b c

theorem new_grid {a b c : ℕ} (hs : Strict a b c) (hk : NewCover a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hk with h|h|h|h|h|h
  · obtain ⟨d,q,s,j,hE,hd,hq,hs2,hqs,hds,hL,hp⟩ := h
    exact AxisGraph.Split.strict_one hs hE hd hq hs2 hqs hds hL hp
  · obtain ⟨d,q,g,z,hE,hg,hz,hd,hL,hq,hh⟩ := h
    exact AxisGraph.Split.strict_fraction_all_widths hs hE hg hz hd hL hq hh
  · obtain ⟨d,q,z,hE,hz,hd,hL,hq,ha⟩ := h
    exact AxisGraph.Split.strict_two hs hE hz hd hL hq ha
  · obtain ⟨m,rfl,rfl,hm,hb,hp⟩ := h
    exact OneSided.Many.long_gap b m hs.ordered₁ hm hb hp
  · exact Packet.Split.grid_keys hs h
  · exact Packet.Split.grid_more hs h

#print axioms new_grid
end RectangularH3.SubmissionWave18
