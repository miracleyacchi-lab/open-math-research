import EvenSmallShortCut0058
import T4EvenArithmetic0143
import OuterSpareArithmetic2333

namespace RectangularH3.Backwards107
/-- On either even parity of the fourth early diagonal old cuts already
exclude the whole region above the exact quadratic b threshold. -/
theorem early_four_even_p24_bound0143 {a b : ℕ} (hs : Strict a b (a+b+2))
    (ha : 8≤a) (he : b%2=0 ∨ a%2=0) (hp : scopeAfterEvenSmallShort0058 a b (a+b+2)) :
    b≤a*a-a := by
  by_contra! hn
  obtain h|h := early_four_even_hits0143 ha hs.ordered₁ he hn
  · obtain ⟨m,hm⟩ := h
    have h37 : scopeAfterG29D2425660203 a b (a+b+2) := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have h1104 : scopeAfterA17FifthD9AndD71104 a b (a+b+2) := h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hhit : allPencilSpareHit0243 a b (a+b+2) :=
      Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hm))
    exact h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2 hhit
  · obtain ⟨h,m,hA,hq⟩ := h
    have hP2 : scopeAfterEvenPureQuota1858 a b (a+b+2) := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact hP2.2.2 ⟨h,m+1,m+2,m+1,m+2,by omega,hq⟩

#print axioms early_four_even_p24_bound0143
end RectangularH3.Backwards107
