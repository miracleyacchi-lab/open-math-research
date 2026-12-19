import CoreFanMotionSeedRestore347
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.Projective.MotionLift
open Matrix Polynomial
noncomputable section

theorem matrix_poly_eq_on_guard540 {K I J : Type*} [Field K] [Infinite K]
    (A B : Matrix I J K[X]) (q : K[X]) (hq : q≠0)
    (h : ∀ t, q.eval t≠0 → atParam A t=atParam B t) : A=B := by
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOfPred_isRoot hq).infinite_compl.mono
  intro t ht
  exact congrFun (congrFun (h t ht) i) j

/-- In the restored fixed pivot chart, the normalized first conormal
coefficient is the fixed linear pair readout of the original velocity.
No choice of derivative is made separately from the word curve. -/
theorem gale_pivot_conormal_coefficient540
    {K V H W : Type*} [Field K] [Infinite K] [Fintype W] [DecidableEq W]
    {D : H ⊕ W → Type*} [∀ i, Fintype (D i)]
    (B : (i : H ⊕ W) → D i → V → K)
    (S : Matrix W W K) (hS : IsUnit S.det) (T : Matrix V W K[X])
    (N : Matrix ((i : H ⊕ W) × D i) Unit K[X])
    (f g : Matrix ((i : H ⊕ W) × D i) Unit K)
    (d q : K[X]) (hq : q≠0)
    (hf : (pairValues B f).submatrix _root_.id Sum.inr = atParam T 0 * S)
    (hN : pCoeff 1 N=d.coeff 1 • f+g)
    (hRead : ∀ t, q.eval t≠0 → atParam T t * S =
      (pairValues B (atParam N t)).submatrix _root_.id Sum.inr) :
    pCoeff 1 T - d.coeff 1 • atParam T 0 =
      (pairValues B g).submatrix _root_.id Sum.inr * S⁻¹ := by
  let Q : Matrix V W K[X] := Matrix.of fun v j =>
    ∑ k : D (.inr j), C (B (.inr j) k v) * N ⟨.inr j,k⟩ ()
  have hQ (t : K) : atParam Q t=(pairValues B (atParam N t)).submatrix _root_.id Sum.inr := by
    ext v j
    change (Polynomial.evalRingHom t) (∑ k : D (.inr j), C (B (.inr j) k v) * N ⟨.inr j,k⟩ ()) =
      ∑ k : D (.inr j), B (.inr j) k v * (N ⟨.inr j,k⟩ ()).eval t
    simp [map_sum]
  have hPoly : T*S.map C=Q := matrix_poly_eq_on_guard540 _ _ q hq (fun t ht => by
    rw [atParam_mul,atParam_const,hQ]
    exact hRead t ht)
  have hCoeff := congrArg (pCoeff 1) hPoly
  have hS1 : pCoeff 1 (S.map C)=0 := by ext; simp [pCoeff]
  rw [pCoeff_mul_one,hS1,Matrix.mul_zero,add_zero,coeff_zero_matrix132,atParam_const] at hCoeff
  have hQ1 : pCoeff 1 Q=(pairValues B (pCoeff 1 N)).submatrix _root_.id Sum.inr := by
    ext v j
    simp only [Q,pCoeff,pairValues,Matrix.of_apply,Matrix.submatrix_apply,id_eq,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  rw [hQ1,hN] at hCoeff
  have hlin : (pairValues B (d.coeff 1 • f+g)).submatrix _root_.id Sum.inr =
      d.coeff 1 • (pairValues B f).submatrix _root_.id Sum.inr +
        (pairValues B g).submatrix _root_.id Sum.inr := by
    ext v j
    simp only [pairValues,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hlin,hf] at hCoeff
  have hMul : (pCoeff 1 T - d.coeff 1 • atParam T 0)*S =
      (pairValues B g).submatrix _root_.id Sum.inr := by
    rw [Matrix.sub_mul,Matrix.smul_mul,hCoeff,add_comm,add_sub_cancel_right]
  have hFin := congrArg (fun M : Matrix V W K => M*S⁻¹) hMul
  rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hS,Matrix.mul_one] at hFin

#print axioms matrix_poly_eq_on_guard540
#print axioms gale_pivot_conormal_coefficient540
end
end RectangularH3.Projective.MotionLift
