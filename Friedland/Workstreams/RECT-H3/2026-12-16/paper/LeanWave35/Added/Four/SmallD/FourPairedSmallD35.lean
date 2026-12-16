import FourPairedParameters35
import WideAllThird35
import OddParams29

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym

theorem paired_axis_bound35 {b c : ℕ} (H : Paired b c) :
    ∃ D, expected 4 b c=2*(b+D)+1 ∧ b≤(2*D+1)*(D+2)+2*D+1 := by
  obtain ⟨D,k,l,δ,hb,_,hr,_,hδ,_,hl,_,hg,_,_⟩ := H
  exact ⟨D,hr,PairedArithmetic.b_bound35 hb hl hδ hg⟩

/-- All Paired instances in the first two D layers reduce to four
explicit pairs, independent of how large a width was allowed. -/
theorem paired_small_D35 {b c : ℕ} (H : Paired b c)
    (hr : expected 4 b c ≤ 2*(b+2)+1) :
    (b=12 ∧ c=18) ∨ (b=10 ∧ c=20) ∨ (b=24 ∧ c=32) ∨ (b=25 ∧ c=33) := by
  obtain ⟨D,k,l,δ,hb,hc,hR,hd,hδ,_,hl,_,hg,hx,_⟩ := H
  rcases PairedArithmetic.small_D35 hb hc hd hδ hl hg hx (show D≤2 by omega) with h|h
  · exact .inl h.2
  · exact .inr h.2

/-- The first paired layer is entirely covered by the true half-rate
witness, not by finite enumeration up to a guessed width cutoff. -/
theorem paired_D_one_grid35 {b c : ℕ} (hs : Strict 4 b c) (H : Paired b c)
    (hr : expected 4 b c ≤ 2*(b+1)+1) :
    GridSpan 4 b c (expected 4 b c) := by
  obtain ⟨D,k,l,δ,hb,hc,hR,hd,hδ,_,hl,_,hg,hx,_⟩ := H
  have hD : D≤1 := by omega
  rcases PairedArithmetic.small_D35 hb hc hd hδ hl hg hx (by omega) with h|h
  · apply Wide29.half_third hs
    exact ⟨3,by omega⟩
  · omega

/-- Exactly one literal remains in the first two D layers, using
the completed denominator ≤4 branch for the other three. -/
theorem paired_D_two_iff35 :
    (∀ b c, Strict 4 b c → Paired b c → expected 4 b c≤2*(b+2)+1 →
      GridSpan 4 b c (expected 4 b c)) ↔ GridSpan 4 24 32 53 := by
  constructor
  · intro h
    have hs : Strict 4 24 32 := ⟨by decide,by decide,by decide,by decide⟩
    have hh : Paired 24 32 :=
      ⟨2,21,5,1,by decide,by decide,by decide,by decide,by decide,
        by decide,by decide,by decide,by decide,by decide,by decide⟩
    have he : expected 4 24 32=53 := by decide
    rw [←he]
    exact h 24 32 hs hh (by decide)
  · intro test b c hs H hr
    obtain ⟨D,k,l,δ,hb,hc,hR,hd,hδ,_,hl,_,hg,hx,_⟩ := H
    rcases PairedArithmetic.small_D35 hb hc hd hδ hl hg hx (show D≤2 by omega) with h|h
    · apply Wide29.half_third hs
      exact ⟨3,by omega⟩
    · rcases h.2 with h₁|h₂|h₃
      · exact Wide29.denominator_le_four hs (q:=4) (by decide) (by decide) ⟨5,by omega⟩
      · obtain ⟨rfl,rfl⟩ := h₂
        have e : expected 4 24 32=53 := by decide
        rwa [e]
      · exact Wide29.denominator_le_four hs (q:=3) (by decide) (by decide) ⟨5,by omega⟩

#print axioms paired_axis_bound35
#print axioms paired_small_D35
#print axioms paired_D_one_grid35
#print axioms paired_D_two_iff35
end RectangularH3.Four.Bins.Shape.Opposite.Asym
