import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ThirdCriticalDeficit101
import ThirdNegativeWidthArithmetic101

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Same ceiling formula as RectangularH3.expected, without importing geometric modules. -/
def thirdLiteralExpected101 (a b c : Nat) : Nat :=
  a*b*c ⌈/⌉ (a+b+c-2)

theorem third_negative_width_literal101 {a b s : ℕ} (ha : 116 ≤ a) (hab : a ≤ b)
    (hneg : s*(a+b-2) < a*b-thirdLiteralExpected101 a b (a+b+1))
    (hband : a*b-thirdLiteralExpected101 a b (a+b+1)<(s+1)*(a+b-2-s)) :
    6*a ≤ b ∧ 696 ≤ b :=
  third_negative_width_arithmetic101 ha (third_quarter_deficit101 ha hab) hneg hband

/-- The large-width variant of the paper's four-owner hypothesis implies
the exact ceiling-rank equality and the geometric width bound, integrally. -/
theorem third_four_owner_gate101 {a b : ℕ} (ha : 4≤a)
    (hb : (3*a-1)*(2*a-1)<2*b) :
    17≤b ∧ thirdLiteralExpected101 a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4 := by
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  let W := a*(2*b+3)
  let R := thirdLiteralExpected101 a b (a+b+1)
  let T := W ⌈/⌉ 4
  have ha₁ : 1≤3*a := by omega
  have ha₂ : 1≤2*a := by omega
  have hD0 : 0<D := by dsimp [D]; omega
  have hwidth : 77 ≤ (3*a-1)*(2*a-1) := Nat.mul_le_mul (show 11 ≤ 3*a-1 by omega) (show 7 ≤ 2*a-1 by omega)
  refine ⟨by omega,?_⟩
  change R=T
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  have hR : R=N ⌈/⌉ D := by simp only [R,thirdLiteralExpected101,hden,N]
  have hleft : 4*N + a*(6*a-3)=W*D := by
    have hD1 : D+1=2*a+2*b := by dsimp [D]; omega
    have h6 : 6*a-3+3=6*a := by omega
    have h₁ := congrArg (fun t : ℕ => W*t) hD1
    have h₂ := congrArg (fun t : ℕ => a*t) h6
    dsimp [W,N] at *
    nlinarith only [h₁,h₂]
  have hprod : (3*a-1)*(2*a-1)+(2*a-1)=a*(6*a-3) := by
    have h₁ : (3*a-1)+1=3*a := Nat.sub_add_cancel ha₁
    have h₂ : (2*a-1)+1=2*a := Nat.sub_add_cancel ha₂
    have h₃ : 3*(2*a-1)=6*a-3 := by omega
    calc
      _ = ((3*a-1)+1)*(2*a-1) := by ring
      _ = a*(3*(2*a-1)) := by rw [h₁]; ring
      _ = _ := by rw [h₃]
  have hsmall : a*(6*a-3) < D := by dsimp [D]; omega
  have hN : N ≤ D*R := (ceilDiv_le_iff_le_mul hD0).mp hR.ge
  have hWt : W ≤ 4*T := (ceilDiv_le_iff_le_mul (by decide : 0<4)).mp le_rfl
  have hRT : R≤T := by
    rw [hR,ceilDiv_le_iff_le_mul hD0]
    have h := Nat.mul_le_mul_right D hWt
    nlinarith only [h,hleft]
  have hTR : T≤R := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0<4)).mpr
    by_contra! hh
    have hW : (4*R+1)*D ≤ W*D := Nat.mul_le_mul_right _ (by omega)
    have hN4 := Nat.mul_le_mul_left 4 hN
    nlinarith only [hW,hN4,hleft,hsmall]
  exact Nat.le_antisymm hRT hTR

#print axioms third_negative_width_literal101
#print axioms third_four_owner_gate101
end RectangularH3.EarlyTransport46
