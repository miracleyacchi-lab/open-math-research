import PaperSixFreeCount82
import PaperNestedFlag89

/-! The extra support plane contributes only its free graph coefficients
in the enclosing plane, not an independently variable ambient basis. -/
namespace RectangularH3.Paper
open Matrix
variable {J P : Type*} [Fintype J] [Fintype P]

theorem free_flag_slots89 (e : P ↪ J)
    [Fintype (Set.range e)] [Fintype {j : J // j ∉ Set.range e}] :
    Fintype.card ({j : J // j ∉ Set.range e} × P) =
      Fintype.card P * (Fintype.card J - Fintype.card P) := by
  rw [Fintype.card_prod, pivot_complement_card82 e, Nat.mul_comm]

theorem six_augmented_chart_card89 (b₀ E z g p : ℕ)
    (e : ∀ c : SixCell76 b₀, SixPort76 g c ↪ Fin E)
    [∀ c, Fintype (Set.range (e c))]
    [∀ c, Fintype {j : Fin E // j ∉ Set.range (e c)}]
    (s : Fin p ↪ Fin z)
    [Fintype (Set.range s)] [Fintype {j : Fin z // j ∉ Set.range s}] :
    Fintype.card (SixChartVar82 b₀ E z g (fun c => {j : Fin E // j ∉ Set.range (e c)}) ⊕
       ({j : Fin z // j ∉ Set.range s} × Fin p)) + 6*(b₀+10)*g =
    Fintype.card (SixCell76 b₀)*E+z*(E-z)+6*g*(z-g)+p*(z-p) := by
  have h := six_chart_physical82 b₀ E z g e
  rw [Fintype.card_sum,free_flag_slots89 s]
  simp only [Fintype.card_fin]
  omega

#print axioms free_flag_slots89
#print axioms six_augmented_chart_card89
end RectangularH3.Paper
