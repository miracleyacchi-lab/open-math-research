import SharedSpineLiteralPivotKernel
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace RectangularH3.SharedSpine
open Matrix Polynomial

theorem coeff_one_mv_original {I J : Type*} [Fintype J]
    (A : Matrix I J ℂ[X]) (v : J → ℂ[X]) :
    (fun i => (A *ᵥ v) i |>.coeff 1) =
      (A.map (Polynomial.evalRingHom 0)) *ᵥ (fun j => (v j).coeff 1) +
      (A.map (fun p => p.coeff 1)) *ᵥ (fun j => (v j).eval 0) := by
  classical
  have h (p q : ℂ[X]) : (p*q).coeff 1 =
      p.eval 0 * q.coeff 1 + p.coeff 1 * q.eval 0 := by
    rw [Polynomial.coeff_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero]
    change (∑ x ∈ Finset.antidiagonal (0+1), p.coeff x.1 * q.coeff x.2) = _
    rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  funext i
  simp only [Matrix.mulVec,dotProduct,Polynomial.finsetSum_coeff,h,Finset.sum_add_distrib,
    Matrix.map_apply,Pi.add_apply]
  rfl

/-- Any honest original first-order kernel jet at an invertible base pivot
has an exact polynomial realization on the same curve. Start from the
usual section through v₀, and extend the derivative discrepancy, which is
in the base kernel, using the *same* pivot. -/
theorem fixed_pivot_section_original_jet
    {I J p u q : Type*} [Fintype J] [Fintype p] [DecidableEq p] [Fintype q]
    (A : Matrix I J ℂ[X]) (er : p ⊕ u ≃ I) (ec : p ⊕ q ≃ J)
    (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
    (D : Matrix u p ℂ[X]) (E : Matrix u q ℂ[X])
    (hblock : A.submatrix er ec = Matrix.fromBlocks B C D E)
    (hminor : ∀ i j, (Matrix.fromBlocks B
      (fun k (_ : Unit) => C k j)
      (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j)).det = 0)
    (hB : (B.map (Polynomial.evalRingHom 0)).det ≠ 0)
    (v₀ v₁ : J → ℂ) (h₀ : A.map (Polynomial.evalRingHom 0) *ᵥ v₀ = 0)
    (h₁ : A.map (Polynomial.evalRingHom 0) *ᵥ v₁ +
      A.map (fun p => p.coeff 1) *ᵥ v₀ = 0) :
    ∃ N : J → ℂ[X], A *ᵥ N = 0 ∧ (∀ i, (N i).eval 0 = v₀ i) ∧ ∀ i, (N i).coeff 1 = v₁ i := by
  classical
  obtain ⟨N,hN,hN₀⟩ := fixed_pivot_section_original_indices A er ec B C D E hblock hminor hB v₀ h₀
  have hNc := coeff_one_mv_original A N
  rw [hN,funext hN₀] at hNc
  have hz : A.map (Polynomial.evalRingHom 0) *ᵥ (fun j => (N j).coeff 1) +
      A.map (fun p => p.coeff 1) *ᵥ v₀ = 0 := hNc.symm.trans (funext fun i => by simp)
  let v := v₁ - fun j => (N j).coeff 1
  have hv : A.map (Polynomial.evalRingHom 0) *ᵥ v = 0 := by
    change A.map (Polynomial.evalRingHom 0) *ᵥ (v₁ - _) = 0
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr (add_right_cancel (h₁.trans hz.symm))
  obtain ⟨K,hK,hK₀⟩ := fixed_pivot_section_original_indices A er ec B C D E hblock hminor hB v hv
  refine ⟨(fun i => N i + X * K i), ?_, ?_, ?_⟩
  · funext i
    have hn := congrFun hN i
    have hk := congrFun hK i
    change (∑ j, A i j * N j) = (0 : ℂ[X]) at hn
    change (∑ j, A i j * K j) = (0 : ℂ[X]) at hk
    change (∑ j, A i j * (N j + X * K j)) = (0 : ℂ[X])
    simp_rw [mul_add, Finset.sum_add_distrib, hn, zero_add]
    have hmul (j : J) : A i j * (X * K j) = X * (A i j * K j) := by ring
    simp_rw [hmul]
    rw [← Finset.mul_sum, hk, mul_zero]
  · intro i
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,hN₀]
  · intro i
    change ((N i) + X * K i).coeff 1 = v₁ i
    rw [Polynomial.coeff_add]
    have hx : (X * K i).coeff 1 = v i := by
      rw [Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero]
      exact hK₀ i
    rw [hx]
    change (N i).coeff 1 + (v₁ i - (N i).coeff 1) = v₁ i
    ring

#print axioms fixed_pivot_section_original_jet
end RectangularH3.SharedSpine
