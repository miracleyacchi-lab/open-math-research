import SecondNormalCore
import Odd5_4_11_25Grid

/-! Once the first fixed GF(5) certificate is checked, there are just
two fixed modular GridSpan inputs left in the full strict E=L+2 layer. -/
namespace RectangularH3.Four

theorem grid_4_11_25_mod5 : GridSpan 4 11 25 (expected 4 11 25) := by
  exact Packed5.Odd5_4_11_25.grid

theorem strict_second_of_two
    (g25 : GridSpan 4 25 66 (expected 4 25 66))
    (g27 : GridSpan 4 27 72 (expected 4 27 72))
    {a b c : ℕ} (h : Strict a b c) (hE : deficit a b c = L a b+2) :
    GridSpan a b c (expected a b c) :=
  strict_second_of_pressure grid_4_11_25_mod5 g25 g27 h hE

theorem strict_second_except_two {a b c : ℕ} (h : Strict a b c)
    (hE : deficit a b c = L a b+2) (h25 : (a,b,c) ≠ (4,25,66))
    (h27 : (a,b,c) ≠ (4,27,72)) : GridSpan a b c (expected a b c) := by
  by_cases h4 : a=4
  · subst a
    by_cases hP : FourPressureResidue b c
    · rcases hP with h₀|h₁|h₂
      · rcases Prod.mk.inj h₀ with ⟨rfl,rfl⟩
        exact grid_4_11_25_mod5
      · rcases Prod.mk.inj h₁ with ⟨rfl,rfl⟩
        exact (h25 rfl).elim
      · rcases Prod.mk.inj h₂ with ⟨rfl,rfl⟩
        exact (h27 rfl).elim
    · exact four_second_except_pressure h hE hP
  rcases Nat.even_or_odd (a+b) with he|⟨m,hm⟩
  · exact even_grid h hE he
  · have ha := h.first
    exact odd_second_of_broad
      (fun _ _ _ _ h ha hE hab hm hb _ => odd_shared_large_grid h ha hE hab hm hb)
      h (by omega) hE hm

#print axioms strict_second_except_two
end RectangularH3.Four
