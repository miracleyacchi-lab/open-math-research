import FourOddSlack

/-! The four-row odd second-normal layer is symbolic outside exact
one small width and the three positive shortfall formats. -/
namespace RectangularH3.Four

def FourOddResidue (b c : ℕ) : Prop :=
  (b,c)=(7,13) ∨ (b,c)=(11,25) ∨ (b,c)=(25,66) ∨ (b,c)=(27,72)

/-- No exhaustive tensor test occurs in this uniform theorem. -/
theorem four_odd_second_except_residue {b c m : ℕ}
    (h : Strict 4 b c) (hE : deficit 4 b c = L 4 b+2) (hab : 4+b=2*m+1)
    (hne : ¬ FourOddResidue b c) : GridSpan 4 b c (expected 4 b c) := by
  by_cases hb : b ≤ 6
  · exact grid_through_six 4 b c h hb
  by_cases hm : m < 6
  · have h₇ : b=7 := by omega
    subst b
    have hC := four_seven_second_critical hE
    exact (hne (Or.inl (Prod.ext rfl hC))).elim
  by_cases hc : c ≤ (expected 4 b c-c)*(m-1)
  · exact four_odd_slack_grid h hE hab (by omega) hc
  exact (hne (Or.inr (four_odd_pressure h hE hab (by omega) (lt_of_not_ge hc)))).elim

theorem four_odd_second_of_four
    (h₇ : GridSpan 4 7 13 (expected 4 7 13))
    (h₁₁ : GridSpan 4 11 25 (expected 4 11 25))
    (h₂₅ : GridSpan 4 25 66 (expected 4 25 66))
    (h₂₇ : GridSpan 4 27 72 (expected 4 27 72))
    {b c m : ℕ} (h : Strict 4 b c) (hE : deficit 4 b c = L 4 b+2)
    (hab : 4+b=2*m+1) : GridSpan 4 b c (expected 4 b c) := by
  by_cases hR : FourOddResidue b c
  · rcases hR with h₀|h₁|h₂|h₃
    · rcases Prod.mk.inj h₀ with ⟨rfl,rfl⟩; exact h₇
    · rcases Prod.mk.inj h₁ with ⟨rfl,rfl⟩; exact h₁₁
    · rcases Prod.mk.inj h₂ with ⟨rfl,rfl⟩; exact h₂₅
    · rcases Prod.mk.inj h₃ with ⟨rfl,rfl⟩; exact h₂₇
  · exact four_odd_second_except_residue h hE hab hR

theorem four_second_of_four
    (h₇ : GridSpan 4 7 13 (expected 4 7 13))
    (h₁₁ : GridSpan 4 11 25 (expected 4 11 25))
    (h₂₅ : GridSpan 4 25 66 (expected 4 25 66))
    (h₂₇ : GridSpan 4 27 72 (expected 4 27 72))
    {b c : ℕ} (h : Strict 4 b c) (hE : deficit 4 b c = L 4 b+2) :
    GridSpan 4 b c (expected 4 b c) := by
  rcases Nat.even_or_odd (4+b) with hE' | ⟨m,hO⟩
  · exact even_grid h hE hE'
  · exact four_odd_second_of_four h₇ h₁₁ h₂₅ h₂₇ h hE hO

#print axioms four_odd_second_except_residue
#print axioms four_second_of_four
end RectangularH3.Four
