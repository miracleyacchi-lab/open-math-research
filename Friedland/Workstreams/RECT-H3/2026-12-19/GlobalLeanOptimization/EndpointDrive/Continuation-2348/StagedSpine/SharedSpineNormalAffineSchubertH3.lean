import SharedSpineNormalScalarCrossGuard
import SharedSpineAffineNormalReadback
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K D B : Type} [Field K] [Infinite K] [Fintype D] [DecidableEq D] [DecidableEq B]
variable {b₀ k f d : ℕ}

set_option maxHeartbeats 650000 in
/-- The originally prescribed Schubert Q is compatible with all original
outside-row scalar extension incidences and one invertible dual Y change.
The result is one nonzero polynomial in the exact common raw H variables. -/
theorem normalAffine_schubert_and_scalar_directness
    {I : Type} [Fintype I] (hfd : f ≤ d) (batch : Fin k → B)
    (hres : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ b₀ + k)
    (g : I → B) (j : I → Fin k) (hOut : ∀ i, batch (j i) ≠ g i)
    (hWidth : ∀ i, d + Fintype.card {a : Fin k // batch a = g i} * f ≤ b₀)
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) K) (hQ : Q ≠ 0) :
    ∃ H : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K, H ≠ 0 ∧
      ∀ x : NormalFrameAffineVars b₀ k f d D → K, eval x H ≠ 0 →
        IsUnit (affineNormalDecodedN x) ∧
        eval (fun t => fullNormalAffineFrame b₀ k f d hfd batch
          (affineNormalDecodedN x) (affineNormalDecodedH x) (affineNormalDecodedTail x)
          t.1 t.2.1 t.2.2) Q ≠ 0 ∧
        ∀ i, LinearIndependent K
          (fun (a : NormalScalarCrossRows batch (g i) d f) (y : Fin b₀) =>
            let p := scalarCrossOriginalIndex hfd batch (g i) (j i) a
            x (.inr (.inl (p.1,.inl y,p.2)))) := by
  classical
  let Q₀ := aeval (fun t => fullNormalAffinePolynomial (K := K) (D := D)
    b₀ k f d hfd batch t.1 t.2.1 t.2.2) Q
  have hQ₀ : Q₀ ≠ 0 := full_normal_Q_pullback_nonzero b₀ k f d hfd batch hres Q hQ
  let N : Matrix (ReserveY b₀ k) (ReserveY b₀ k)
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
    fun i j => X (.inl (i,j))
  have hN : N.det ≠ 0 := by
    let x : NormalFrameAffineVars b₀ k f d D → K :=
      Sum.elim (fun t => if t.1=t.2 then 1 else 0) 0
    have hn : N.map (eval x) = 1 := by
      ext a b
      change eval x (X (.inl (a,b))) = _
      simp [x,Matrix.one_apply]
    intro hzero
    have he : eval x N.det = (N.map (eval x)).det := (eval x).map_det N
    rw [hzero,map_zero,hn,Matrix.det_one] at he
    exact zero_ne_one he
  have he (i : I) : Nonempty (NormalScalarCrossRows batch (g i) d f ↪ Fin b₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [NormalScalarCrossRows] using hWidth i)
  let e (i : I) := Classical.choice (he i)
  let Y i := normalScalarCrossGuard (K := K) (D := D) hfd batch (g i) (j i) (e i)
  refine ⟨Q₀ * (N.det * ∏ i, Y i),mul_ne_zero hQ₀ (mul_ne_zero hN
    (Finset.prod_ne_zero_iff.mpr (fun i _ => normalScalarCrossGuard_ne_zero hfd batch _ _ (hOut i) _))),?_⟩
  intro x hx
  simp only [map_mul,map_prod] at hx
  have hd := left_ne_zero_of_mul (right_ne_zero_of_mul hx)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_),?_,?_⟩
  · have h : eval x N.det = (N.map (eval x)).det := (eval x).map_det N
    have hread : N.map (eval x) = affineNormalDecodedN x := by
      ext a b
      exact MvPolynomial.eval_X _
    rw [hread] at h
    exact h ▸ hd
  · exact actual_affine_readback_schubert_Q hfd batch Q x (left_ne_zero_of_mul hx)
  · intro i
    exact normalScalarCrossGuard_reads_direct hfd batch (g i) (j i) (e i) x
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hx))) i (Finset.mem_univ i))

#print axioms normalAffine_schubert_and_scalar_directness
end RectangularH3.SharedSpine
