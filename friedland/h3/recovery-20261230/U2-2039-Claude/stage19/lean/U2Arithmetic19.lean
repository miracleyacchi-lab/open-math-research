import GeminiLargeA12Core
import GeminiRest5Core
import GeminiF2Core
import GeminiSmallBCore
import GeminiThm74Core

namespace RectangularH3.U2Jan
open GeminiU2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
variable {a b c d E r k : Nat}

/-- Convert the two positive parts in (26) precisely, including the constant 1. -/
theorem nat26 {l : Nat} (hcr : c ≤ r)
    (h : F2Core.Thm74Inequality b c E r d l k) :
    Thm74Core.Thm74Inequality b c E r d l k := by
  intro p g hp1 hpc hpE hg1 hpL hgd hgp
  have h1 := h p g hp1 (by omega) hg1 (by omega) (by omega)
  dsimp only at h1
  have hrc : ((r - c : Nat) : Int) = (r : Int) - (c : Int) := by omega
  have hEp : ((E - p : Nat) : Int) = (E : Int) - (p : Int) := by omega
  have hdg : ((d - g : Nat) : Int) = (d : Int) - (g : Int) := by omega
  have ht1 : max (0 : Int) (1 + ((r : Int) - (c : Int)) * (p : Int) - (r : Int) * (g : Int)) =
      (((1 + (r - c) * p) - r * g : Nat) : Int) := by
    have hmul1 : (((r - c) * p : Nat) : Int) = ((r : Int) - (c : Int)) * (p : Int) := by
      rw [Int.natCast_mul, hrc]
    have hmul2 : ((r * g : Nat) : Int) = (r : Int) * (g : Int) := Int.natCast_mul r g
    omega
  have ht2 : max (0 : Int) ((E : Int) - (p : Int) - (k : Int) * ((d : Int) - (g : Int))) =
      (((E - p) - k * (d - g) : Nat) : Int) := by
    have hmul : ((k * (d - g) : Nat) : Int) = (k : Int) * ((d : Int) - (g : Int)) := by
      rw [Int.natCast_mul, hdg]
    omega
  rw [ht1, ht2, ← hEp] at h1
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [← Int.mul_assoc (k : Int) (p : Int)]
  exact h1


/-- The complete numerical part of the large-a argument, using only the
    scalar inequalities projected from the original U2 scope. -/
theorem arithmetic {l : Nat}
    (ha : 12 ≤ a) (ab : a ≤ b) (hb : 70 ≤ b)
    (hl : l+2 = a+b) (eq : E = l+d) (vol : r+E = a*b) (cost : c*E ≤ r*l)
    (dp : 2 ≤ d) (sq : E < d*d)
    (u : 3*d < l) (rate : 111 ≤ b → 10*d < 3*l)
    (bd : Core.Bounds986 a b d l)
    (strip : b < 3500 ∨ 4*a < b ∨ d < 16)
    (nr : ¬ Core.Corr715 a b E r d l) :
    b < 3500 ∧ (501 ≤ b → 2*b < 3*a) ∧ 5*b ≤ 16*a ∧ d ≤ b-2 ∧
    Thm74Core.Thm74Inequality b c E r d l (F2Core.K74 a b E d) ∧
    ∀ H, Thm74Core.StrictVariableExcess b c E r d l (F2Core.K74 a b E d) H := by
  have cr := (F2Core.cost_to_he_ge_rd eq (by omega) cost).1
  have bound : b < 3500 := by
    by_cases large : 3500 ≤ b
    · exact False.elim (nr (Core.corr_a12_ge_3500 ha large hl eq vol (rate (by omega)) bd strip sq))
    omega
  have ratio (big : 501 ≤ b) : 2*b < 3*a := by
    by_cases wide : 3*a ≤ 2*b
    · exact False.elim (nr (Core.corr_a12_3a_le_2b ha big wide hl eq vol (rate (by omega)) bd sq))
    omega
  have aspect : 5*b ≤ 16*a := by
    by_cases wide : 16*a < 5*b
    · by_cases big : 100 ≤ b
      · exact False.elim (nr (SmallBCore.corr715_of_16a_lt_5b ha big wide hl eq vol u sq bd))
      exact False.elim (nr (Rest5Core.corr715_a12_70_99_16a_lt_5b ha hb (by omega) wide hl eq vol u sq bd))
    omega
  have main : d ≤ b-2 ∧ Thm74Core.Thm74Inequality b c E r d l (F2Core.K74 a b E d) := by
    by_cases big : 501 ≤ b
    · obtain ⟨_,db,_,ineq⟩ := F2Core.f2_thm74 ab big (ratio big) hl eq vol cost bd sq
      exact ⟨db,nat26 cr ineq⟩
    have kn : SmallBCore.K74 a b E d = F2Core.K74 a b E d := by
      unfold SmallBCore.K74 F2Core.K74 F2Core.H74
      rw [show d+a-3 = d+(a-3) by omega]
      rfl
    have cond : 2 ≤ d ∧ d ≤ b-2 ∧ F2Core.Cond28 b E r d (SmallBCore.K74 a b E d) := by
      by_cases mid : 100 ≤ b
      · rcases SmallBCore.small_b_a12_ge_100 ha ab mid (by omega) hl eq vol u sq bd with t|t
        · exact False.elim (nr t)
        exact t
      rcases Rest5Core.small_b_a12_70_99 ha ab hb (by omega) hl eq vol u sq bd with t|t
      · exact False.elim (nr t)
      exact t
    rw [kn] at cond
    exact ⟨cond.2.1,nat26 cr (F2Core.cor75_of_cond28 eq (by omega) cost cond.2.2)⟩
  exact ⟨bound,ratio,aspect,main.1,main.2,
    fun _ => Thm74Core.strictVariableExcess_of_ineq (by omega : 0 < b) main.2⟩

#print axioms nat26
#print axioms arithmetic
end RectangularH3.U2Jan
