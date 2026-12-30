import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/- Independent algebraic reduction; verification evidence is stored separately.
   This lemma proves the algebraic core of the V.4 integer augmentation.
   The kernel identities can subsequently be proved using finite-dimensional
   rank and the literal pivot certificates. -/

namespace RectangularH3.FBOriginalV24

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]
variable {N U P D W G H : Type*}
variable [Fintype N] [Fintype U] [Fintype P] [Fintype D] [Fintype H]
variable [DecidableEq H]

/-- Genuine two-step quotient elimination; no generic-rank premise. -/
theorem augmented_surjective
    (A : Matrix N U K) (B : Matrix P D K)
    (J : Matrix W N K) (F : Matrix G D K)
    (C : H → Matrix N D K)
    (hJ : ∀ x : N → K, J.mulVec x = 0 → ∃ v : U → K, A.mulVec v = x)
    (hF : ∀ x : D → K, F.mulVec x = 0 → ∃ v : P → K, B.transpose.mulVec v = x)
    (surF : Function.Surjective F.mulVec)
    (localOnto : ∀ R : Matrix W G K, ∃ l : H → K,
      (∑ i, l i • (J * C i * F.transpose)) = R) :
    ∀ R : Matrix N D K, ∃ X : Matrix U D K, ∃ Y : Matrix N P K,
      ∃ l : H → K, A * X + Y * B + (∑ i, l i • C i) = R := by
  classical
  intro R
  obtain ⟨l, hl⟩  := localOnto (J * R * F.transpose)
  let S : Matrix N D K := ∑ i, l i • C i
  have hS : J * S * F.transpose = J * R * F.transpose := by
    calc
      J * S * F.transpose = ∑ i, l i • (J * C i * F.transpose) := by
        dsimp only [S]
        let s : Finset H := Finset.univ
        change J * (∑ i ∈ s, l i • C i) * F.transpose =
          ∑ i ∈ s, l i • (J * C i * F.transpose)
        clear_value s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ih]
      _ = J * R * F.transpose := hl
  let T : Matrix N D K := R - S
  have hT : J * (T * F.transpose) = 0 := by
    rw [← Matrix.mul_assoc]
    dsimp only [T]
    rw [Matrix.mul_sub, Matrix.sub_mul, hS, sub_self]
  have cols (g : G) :
      J.mulVec (fun n => (T * F.transpose) n g) = 0 := by
    ext w
    have z := congrArg (fun M : Matrix W G K => M w g) hT
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply,
      Pi.zero_apply] using z
  choose x hx using fun g => hJ _ (cols g)
  let X0 : Matrix U G K := fun u g => x g u
  have hX0 : A * X0 = T * F.transpose := by
    ext n g
    have z := congrFun (hx g) n
    change (∑ u, A n u * x g u) = (T * F.transpose) n g
    simpa only [Matrix.mulVec, dotProduct] using z
  choose v hv using fun u : U => surF (fun g => X0 u g)
  let X : Matrix U D K := fun u d => v u d
  have hX : X * F.transpose = X0 := by
    ext u g
    have z := congrFun (hv u) g
    change (∑ d, v u d * F g d) = X0 u g
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using z
  let T1 : Matrix N D K := T - A * X
  have hT1 : T1 * F.transpose = 0 := by
    dsimp only [T1]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hX, hX0, sub_self]
  have rows (n : N) : F.mulVec (fun d => T1 n d) = 0 := by
    ext g
    have z := congrArg (fun M : Matrix N G K => M n g) hT1
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.zero_apply, Pi.zero_apply, mul_comm] using z
  choose y hy using fun n => hF _ (rows n)
  let Y : Matrix N P K := fun n p => y n p
  have hY : Y * B = T1 := by
    ext n d
    have z := congrFun (hy n) d
    change (∑ p, y n p * B p d) = T1 n d
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using z
  refine ⟨X, Y, l, ?_⟩
  change A * X + Y * B + S = R
  rw [hY]
  dsimp only [T1, T]
  abel

#print axioms augmented_surjective

end RectangularH3.FBOriginalV24
