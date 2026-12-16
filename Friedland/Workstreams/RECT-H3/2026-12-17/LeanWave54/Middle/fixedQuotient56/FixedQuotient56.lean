import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The one fixed-complement chart used in the joint record of MARKED §2.
The recorded change divided by its parameter is proved algebraically;
no analytic differentiation or dominance theorem is assumed. -/
namespace RectangularH3.FixedQuotient56
open scoped Matrix

section Chart
variable {K S N V : Type*} [Field K]
variable [Fintype S] [Fintype N] [DecidableEq N]

def move (B : Matrix S N K) (C : K → Matrix S N K) (t : K) :=
  B + t • C t

noncomputable def retract (P : Matrix N S K) (B' : Matrix S N K) :=
  (P * B')⁻¹ * P

noncomputable def chart (Q : Matrix V S K) (P : Matrix N S K) (B' : Matrix S N K) :=
  Q - (Q * B') * retract P B'

noncomputable def response (Q : Matrix V S K) (P : Matrix N S K)
    (B : Matrix S N K) (C : K → Matrix S N K) (t : K) :=
  (Q * C t) * retract P (move B C t)

theorem retract_owners {P : Matrix N S K} {B' : Matrix S N K}
    (h : IsUnit (P * B').det) : retract P B' * B' = 1 := by
  rw [retract, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h]

/-- Exact for the varied owners, not just those at parameter zero. -/
theorem chart_kills {Q : Matrix V S K} {P : Matrix N S K} {B' : Matrix S N K}
    (h : IsUnit (P * B').det) : chart Q P B' * B' = 0 := by
  rw [chart, Matrix.sub_mul, Matrix.mul_assoc, retract_owners h, Matrix.mul_one, sub_self]

theorem chart_complement {Q : Matrix V S K} {P : Matrix N S K} {B' : Matrix S N K}
    (S₀ : Matrix S V K) [DecidableEq V] (hp : P * S₀ = 0) (hq : Q * S₀ = 1) :
    chart Q P B' * S₀ = 1 := by
  rw [chart, Matrix.sub_mul, Matrix.mul_assoc,
    show retract P B' * S₀ = 0 by rw [retract, Matrix.mul_assoc, hp, Matrix.mul_zero],
    Matrix.mul_zero, hq, sub_zero]

/-- Every cell has an actual owner/complement decomposition. In
particular the common quotient has no extra kernel directions. -/
theorem chart_reconstruct [Fintype V] [DecidableEq S]
    (B B' : Matrix S N K) (S₀ : Matrix S V K) (P : Matrix N S K) (Q : Matrix V S K)
    (h : B*P + S₀*Q = 1) (hi : IsUnit (P*B').det) :
    B' * retract P B' + S₀ * chart Q P B' = 1 := by
  have hrec : B' = B * (P * B') + S₀ * (Q * B') := by
    simp only [← Matrix.mul_assoc, ← Matrix.add_mul, h, Matrix.one_mul]
  have hR : (P * B') * retract P B' = P := by
    rw [retract, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.one_mul]
  have he : B' * retract P B' = B*P + S₀*((Q*B')*retract P B') := by
    calc
      B' * retract P B' = (B*(P*B')+S₀*(Q*B')) * retract P B' :=
        congrArg (· * retract P B') hrec
      _ = B*P + S₀*((Q*B')*retract P B') := by
        rw [Matrix.add_mul, Matrix.mul_assoc B, Matrix.mul_assoc S₀, hR]
  rw [he, chart, Matrix.mul_sub, ← h]
  abel

theorem chart_eq {Q : Matrix V S K} {P : Matrix N S K}
    {B : Matrix S N K} (C : K → Matrix S N K)
    (h : Q * B = 0) (t : K) :
    chart Q P (move B C t) = Q - t • response Q P B C t := by
  unfold chart response
  rw [show Q * move B C t = t • (Q * C t) by
    simp [move, Matrix.mul_add, Matrix.mul_smul, h]]
  rw [Matrix.smul_mul]

theorem response_zero {Q : Matrix V S K} {P : Matrix N S K}
    {B : Matrix S N K} {C : K → Matrix S N K} (h : P * B = 1) :
    response Q P B C 0 = Q * C 0 * P := by
  simp [response,retract,move,h]

/-- The exact difference quotient away from zero; its right hand side
has a regular extension when P*B=1. -/
theorem slope_eq {Q : Matrix V S K} {P : Matrix N S K} {B : Matrix S N K}
    (C : K → Matrix S N K) (h : Q*B=0) {t : K} (ht : t ≠ 0) :
    t⁻¹ • (chart Q P (move B C t) - Q) = - response Q P B C t := by
  rw [chart_eq C h, sub_sub_cancel_left, smul_neg, smul_smul,
    inv_mul_cancel₀ ht, one_smul]

/-- Numerator and denominator of the extended slope. The matrices
on the right involve only C, multiplication, determinant and cofactors. -/
theorem response_clear {Q : Matrix V S K} {P : Matrix N S K}
    {B : Matrix S N K} (C : K → Matrix S N K) (t : K)
    (h : (P*move B C t).det ≠ 0) :
    (P*move B C t).det • response Q P B C t =
      (Q*C t) * (P*move B C t).adjugate * P := by
  unfold response retract
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Ring.inverse_eq_inv, mul_inv_cancel₀ h, one_smul]
  simp only [Matrix.mul_assoc]

end Chart

section Product
variable {K I J N : Type*} [Field K]

def initial (x : N → I → K) (y : N → J → K) : Matrix (I × J) N K :=
  fun c r => x r c.1 * y r c.2

def chord (x dx : N → I → K) (y dy : N → J → K)
    (t : K) : Matrix (I × J) N K :=
  fun c r => dx r c.1 * y r c.2 + x r c.1 * dy r c.2 + t * (dx r c.1 * dy r c.2)

/-- Every point on this family comes from literal rank-one paths. -/
theorem product_path (x dx : N → I → K) (y dy : N → J → K) (t : K) :
    move (initial x y) (chord x dx y dy) t =
    initial (fun r i => x r i + t * dx r i) (fun r j => y r j + t * dy r j) := by
  ext c r
  simp [move,initial,chord]
  ring

end Product

#print axioms retract_owners
#print axioms chart_kills
#print axioms chart_complement
#print axioms chart_reconstruct
#print axioms slope_eq
#print axioms response_zero
#print axioms response_clear
#print axioms product_path
end RectangularH3.FixedQuotient56
