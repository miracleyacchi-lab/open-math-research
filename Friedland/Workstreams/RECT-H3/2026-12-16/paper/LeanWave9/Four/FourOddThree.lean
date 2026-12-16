import FourOddLayer
import BinaryScope4_7

/-! Exact kernel-checked coverage outside the three pressure formats,
combining the earlier small-width tables and the uniform padded proof. -/
namespace RectangularH3.Four

def FourPressureResidue (b c : ℕ) : Prop :=
  (b,c)=(11,25) ∨ (b,c)=(25,66) ∨ (b,c)=(27,72)

theorem four_odd_second_except_pressure {b c m : ℕ}
    (h : Strict 4 b c) (hE : deficit 4 b c = L 4 b+2) (hab : 4+b=2*m+1)
    (hne : ¬ FourPressureResidue b c) : GridSpan 4 b c (expected 4 b c) := by
  by_cases hb : b≤7
  · by_cases hs : b≤6
    · exact grid_through_six 4 b c h hs
    · have hb' : b=7 := by omega
      subst b
      exact Binary.all_grid_4_7 h
  apply four_odd_second_except_residue h hE hab
  rintro (h₇|hr)
  · have hh := congrArg Prod.fst h₇
    change b=7 at hh
    omega
  · exact hne hr

theorem four_second_except_pressure {b c : ℕ} (h : Strict 4 b c)
    (hE : deficit 4 b c = L 4 b+2) (hne : ¬ FourPressureResidue b c) :
    GridSpan 4 b c (expected 4 b c) := by
  rcases Nat.even_or_odd (4+b) with he|⟨m,ho⟩
  · exact even_grid h hE he
  · exact four_odd_second_except_pressure h hE ho hne

theorem four_second_of_pressure
    (h₁₁ : GridSpan 4 11 25 (expected 4 11 25))
    (h₂₅ : GridSpan 4 25 66 (expected 4 25 66))
    (h₂₇ : GridSpan 4 27 72 (expected 4 27 72))
    {b c : ℕ} (h : Strict 4 b c) (hE : deficit 4 b c = L 4 b+2) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hP : FourPressureResidue b c
  · rcases hP with h₀|h₁|h₂
    · rcases Prod.mk.inj h₀ with ⟨rfl,rfl⟩; exact h₁₁
    · rcases Prod.mk.inj h₁ with ⟨rfl,rfl⟩; exact h₂₅
    · rcases Prod.mk.inj h₂ with ⟨rfl,rfl⟩; exact h₂₇
  · exact four_second_except_pressure h hE hP

#print axioms four_odd_second_except_pressure
#print axioms four_second_except_pressure
#print axioms four_second_of_pressure
end RectangularH3.Four
