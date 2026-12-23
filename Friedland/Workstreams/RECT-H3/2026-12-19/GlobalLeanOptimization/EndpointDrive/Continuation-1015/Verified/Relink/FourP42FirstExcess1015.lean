import FourS1ShortCutP411015
import FourP40Excess0933
import FourSmallTop1015

namespace RectangularH3.Backwards107
/-- In the actual P42 rank-top scope, all first and second deficits on
the four-axis are absent. For b=4 the existing rank-top classification
excludes the format without a new geometric certificate. -/
theorem four_p42_excess_residual1015 {b c s : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFourFirstExcessShort1015 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hs0 : 0<s) : 3≤s := by
  have h40 : scopeAfterFourFirstExcess0933 4 b c := hp.1.1
  rcases four_p40_excess_residual0933 hs h40 he hs0 with hb|hs3
  · have h39 := h40.1
    have hsmall := four_p39_small_top1015 hs h39 htop hb
    have hb5 : 5≤b := by
      rcases hsmall with h|h|h|h|h <;> have hh := congrArg Prod.fst h <;> omega
    have hs1 : s≠1 := by
      intro h
      exact hp.2.2 ⟨rfl,hb5,hb,by omega⟩
    have hs2 : s≠2 := by
      intro h
      exact p37_no_second_excess0853 hs h40.1.1.1 (by omega)
    omega
  · exact hs3

theorem four_p42_small_top1015 {b c : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFourFirstExcessShort1015 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c)) (hb : b<10) :
    (b,c)=(9,15) ∨ (b,c)=(9,17) := by
  have h40 : scopeAfterFourFirstExcess0933 4 b c := hp.1.1
  have hsmall := four_p39_small_top1015 hs h40.1 htop hb
  rcases hsmall with h|h|h|h|h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact False.elim (by have hh := four_p42_excess_residual1015 (s:=1) hs hp htop (by decide) (by decide); omega)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact False.elim (by have hh := four_p42_excess_residual1015 (s:=1) hs hp htop (by decide) (by decide); omega)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact False.elim (by have hh := four_p42_excess_residual1015 (s:=1) hs hp htop (by decide) (by decide); omega)
  · exact .inl h
  · exact .inr h
#print axioms four_p42_excess_residual1015
#print axioms four_p42_small_top1015
end RectangularH3.Backwards107
