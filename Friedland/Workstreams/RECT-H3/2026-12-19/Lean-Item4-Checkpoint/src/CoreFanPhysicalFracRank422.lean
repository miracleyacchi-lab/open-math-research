import CoreFanPhysicalFracIndependent415
import CoreFanRecordAligned304
import Mathlib.RingTheory.Localization.Integer

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators nonZeroDivisors
noncomputable section

/-- Specialize fraction-field row surjectivity without choosing any
minor: clear a whole right inverse by one common denominator. -/
theorem physical_fraction_jac_rank_seed422 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ) (hD : D ≠ 0)
    (h : Function.Surjective ((fanRecordJacNum286 D A).map
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))).mulVec) :
    ∃ x, eval x D ≠ 0 ∧ Function.Surjective (fanRecordJac286 D A x).mulVec := by
  classical
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let f := algebraMap R K
  let M := fanRecordJacNum286 D A
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun ij : σ × τ => N ij.1 ij.2)
  choose g hg using hq
  let B : Matrix σ τ R := fun i j => g (i,j)
  have hB : B.map f = f q.val • N := by
    ext i j
    change f (g (i,j)) = f q.val * N i j
    simpa only [Algebra.smul_def] using hg (i,j)
  have he : M * B = q.val • 1 := by
    apply Matrix.map_injective (IsFractionRing.injective R K)
    change (M * B).map f = (q.val • (1 : Matrix τ τ R)).map f
    have hN' : M.map f * N = 1 := hN
    rw [Matrix.map_mul,hB,Matrix.mul_smul,hN']
    ext i j
    simp [Matrix.one_apply,apply_ite f]
  have hq0 : q.val ≠ 0 := nonZeroDivisors.ne_zero q.property
  obtain ⟨x,hx⟩ := (show Generic (fun x : σ → ℂ => eval x (D * q.val) ≠ 0) from
    ⟨_,mul_ne_zero hD hq0,fun _ h => h⟩).nonempty
  rw [map_mul] at hx
  have hxD := left_ne_zero_of_mul hx
  have hxq := right_ne_zero_of_mul hx
  have hh := congrArg (fun C : Matrix τ τ R => C.map (eval x)) he
  rw [Matrix.map_mul,fanRecordJac_eval286 D A x hxD,Matrix.smul_mul] at hh
  have hmap : (q.val • (1 : Matrix τ τ R)).map (eval x) =
      eval x q.val • (1 : Matrix τ τ ℂ) := by
    ext i j
    simp [Matrix.one_apply,apply_ite (eval x)]
  rw [hmap] at hh
  refine ⟨x,hxD,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨((eval x q.val)⁻¹ * eval x D ^ 2) • B.map (eval x),?_⟩⟩
  rw [Matrix.mul_smul, ← smul_smul,hh,smul_smul]
  field_simp
  simp

#print axioms physical_fraction_jac_rank_seed422
end
end RectangularH3.FortyEight.SmallWide
