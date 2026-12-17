import PaperActualFlagVariables91
import PaperFlagParameter89
import Mathlib.Tactic.Ring

namespace RectangularH3.Paper
open scoped BigOperators
variable {b E z g k : Nat}
variable (e : Fin z ↪ Fin E) (f : Fin 6 → (Fin g ↪ Fin z)) (s : Fin k ↪ Fin z)
variable (p : ∀ c : SixCell76 b, SixPort76 g c ↪ Fin E)

theorem actual_flag_slot_count91
    [Fintype (Set.range e)] [Fintype (Omitted91 e)]
    [∀ i, Fintype (Set.range (f i))] [∀ i, Fintype (Omitted91 (f i))]
    [Fintype (Set.range s)] [Fintype (Omitted91 s)]
    [∀ c, Fintype (Set.range (p c))] [∀ c, Fintype (Omitted91 (p c))] :
    Fintype.card (ActualFlagSlots91 e f s p)+6*(b+10)*g =
      Fintype.card (SixCell76 b)*E+z*(E-z)+6*g*(z-g)+k*(z-k) := by
  classical
  have hp := six_chart_physical82 b E z g p
  have hc : Fintype.card (ActualFlagSlots91 e f s p) =
      z*(E-z) + (6*g*(z-g) + (k*(z-k) + ∑ c, Fintype.card (Omitted91 (p c)))) := by
    simp only [ActualFlagSlots91,Fintype.card_sum,Fintype.card_sigma,free_flag_slots89,Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [hc]
  have hp' : ((E-z)*z + (6*((z-g)*g) +
      ∑ c : SixCell76 b, Fintype.card (Omitted91 (p c)))) + 6*(b+10)*g =
      Fintype.card (SixCell76 b)*E+z*(E-z)+6*g*(z-g) := by
    simpa only [SixChartVar82,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin] using hp
  have h₁ : (E-z)*z = z*(E-z) := Nat.mul_comm _ _
  have h₂ : 6*((z-g)*g) = 6*g*(z-g) := by ring
  rw [h₁,h₂] at hp'
  omega

#print axioms actual_flag_slot_count91
end RectangularH3.Paper
