import OddSevenT4AfterOddT2ResidualCut2333
import EarlyShortHits0058
import OuterSpareArithmetic2333

namespace RectangularH3.Backwards107

/-- Every true P22 survivor on these early diagonals has a nontrivial
rank correction; the accepted P7/P8/P15/P16/Spare/AllFour cuts suffice. -/
theorem early_short_residual0058 {a b t : ℕ} (hs : Strict a b (a+b-2+t))
    (ha : 8≤a) (hb : 14≤b) (ht : 1≤t) (ht' : t≤3)
    (hp : scopeAfterOddSevenT42333 a b (a+b-2+t)) :
    (4 - (4*((a*(2*b+t)+3)/4)-a*(2*b+t)))*(a+b+(a+b-2+t)-2)
      ≤ a*t*(2*a-4+t) := by
  by_contra! hg
  obtain h|h|h := early_short_hits0058 ha hs.ordered₁ hb ht ht' hg
  · have hP16 : scopeAfterOddFourShortShift2159 a b (a+b-2+t) := hp.1.1.1.1.1.1
    rcases h with h|h|h|h
    · exact hP16.1.1.1.1.1.1.1.1.1.2.2 h
    · exact hP16.2.2 h
    · exact hP16.1.2.2 h
    · exact hP16.1.1.1.1.1.1.1.1.2.2 h
  · have h37 : scopeAfterG29D2425660203 a b (a+b-2+t) :=
      hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have h1104 : scopeAfterA17FifthD9AndD71104 a b (a+b-2+t) :=
      h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    obtain ⟨m,hm⟩ := h
    have hhit : allPencilSpareHit0243 a b (a+b-2+t) :=
      Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hm))
    exact h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2 hhit
  · have h37 : scopeAfterG29D2425660203 a b (a+b-2+t) :=
      hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have h1104 : scopeAfterA17FifthD9AndD71104 a b (a+b-2+t) :=
      h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hhit : thirdAllFourHitNext a b (a+b-2+t) := ⟨h.1,Or.inr h.2⟩
    exact h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2 hhit

#print axioms early_short_residual0058
end RectangularH3.Backwards107
