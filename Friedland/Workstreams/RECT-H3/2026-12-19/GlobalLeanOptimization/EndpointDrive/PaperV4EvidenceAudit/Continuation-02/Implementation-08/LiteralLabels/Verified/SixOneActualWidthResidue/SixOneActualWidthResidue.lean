import SixOneD1OddRoster
import Mathlib.Tactic.Ring
namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

theorem actual_oneUnit_widths {b c : ℕ} (hb : 27 ≤ b)
    (hE : 6*b*(b+4)/(b+4+c) = 2*b+1) :
    c=2*b+5 ∨ c=2*b+6 := by
  have hden : 0 < b+4+c := by omega
  have hlo : (2*b+1)*(b+4+c) ≤ 6*b*(b+4) := by
    rw [← hE]
    exact Nat.div_mul_le_self _ _
  have hhi : 6*b*(b+4) < (2*b+2)*(b+4+c) := by
    rw [show 2*b+2=2*b+1+1 by omega,← hE]
    exact (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self _)
  have hc₀ : 2*b+5 ≤ c := by
    by_contra! hh
    have hmono : (2*b+2)*(b+4+c) ≤ (2*b+2)*(3*b+8) := Nat.mul_le_mul_left _ (by omega)
    have hpoly : (2*b+2)*(3*b+8) ≤ 6*b*(b+4) := by
      have h₁ : (2*b+2)*(3*b+8) = 6*b*b + 22*b+16 := by ring
      have h₂ : 6*b*(b+4) = 6*b*b + 24*b := by ring
      rw [h₁,h₂]
      omega
    exact (not_lt_of_ge (hmono.trans hpoly)) hhi
  have hc₁ : c ≤ 2*b+6 := by
    by_contra! hh
    have hmono : (2*b+1)*(3*b+11) ≤ (2*b+1)*(b+4+c) := Nat.mul_le_mul_left _ (by omega)
    have hpoly : 6*b*(b+4) < (2*b+1)*(3*b+11) := by
      have h₁ : (2*b+1)*(3*b+11) = 6*b*b + 25*b+11 := by ring
      have h₂ : 6*b*(b+4) = 6*b*b + 24*b := by ring
      rw [h₁,h₂]
      omega
    exact (not_lt_of_ge (hmono.trans hlo)) hpoly
  omega

theorem actual_oneUnit_b_residue {b : ℕ} (hb : 27 ≤ b) :
    ∃ k s, b=3*k+s ∧ 9 ≤ k ∧ s<3 := by
  refine ⟨b/3,b%3,?_,?_,Nat.mod_lt _ (by decide)⟩
  · have := Nat.mod_add_div b 3
    omega
  · omega

end RectangularH3.FirstAxes.SixOne
