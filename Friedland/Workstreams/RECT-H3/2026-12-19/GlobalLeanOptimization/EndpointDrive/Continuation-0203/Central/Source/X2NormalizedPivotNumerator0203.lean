import X2NormalizedQuotient0203
import ContactOpen
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact

variable {K N T σ : Type*} [Field K] [Fintype N] [DecidableEq N]

abbrev Poly0203 (σ K : Type*) [Field K] := MvPolynomial σ K

/-- The fixed literal pivot determinant, rather than an independently
chosen quotient. The same formula is used for Y and concatenated Z. -/
noncomputable def pivotQuotientNumerator0203 (A : Matrix N N (Poly0203 σ K))
    (B : Matrix T N (Poly0203 σ K))
    (u : (N → Poly0203 σ K) × (T → Poly0203 σ K)) :
    T → Poly0203 σ K :=
  fun t => A.det*u.2 t - B.mulVec (A.adjugate.mulVec u.1) t

theorem pivot_det_eval0203 (A : Matrix N N (Poly0203 σ K)) (x : σ → K) :
    eval x A.det=(A.map (eval x)).det := by
  exact RingHom.map_det (eval x) A

theorem genuine_pivot_open0203 (A : Matrix N N (Poly0203 σ K))
    (hw : ∃ x : σ → K,(A.map (eval x)).det≠0) :
    Generic (fun x => (A.map (eval x)).det≠0) := by
  obtain ⟨x,hx⟩ := hw
  refine ⟨A.det,?_ ,fun y hy => by simpa only [pivot_det_eval0203] using hy⟩
  intro h
  apply hx
  rw [← pivot_det_eval0203,h,map_zero]

theorem pivot_mulVecLin_bijective0203 (A : Matrix N N K) (h : A.det≠0) :
    Function.Bijective A.mulVecLin := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

noncomputable def pivotTopEqv0203 (A : Matrix N N K) (h : A.det≠0) : (N → K) ≃ₗ[K] (N → K) :=
  LinearEquiv.ofBijective A.mulVecLin (pivot_mulVecLin_bijective0203 A h)

private theorem adjugate_eval_multiplier0203 (A : Matrix N N K) (h : A.det≠0) (u : N → K) :
    A.adjugate.mulVec u = A.det • (pivotTopEqv0203 A h).symm u := by
  let e := pivotTopEqv0203 A h
  apply e.injective
  change A.mulVec (A.adjugate.mulVec u) = A.mulVec (A.det • e.symm u)
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_smul]
  exact congrArg (fun v : N → K => A.det • v) (e.apply_symm_apply u).symm

private theorem eval_mulVec0203 {L R : Type*} [Fintype L]
    (A : Matrix R L (Poly0203 σ K)) (u : L → Poly0203 σ K) (x : σ → K) :
    (fun i => eval x (A.mulVec u i))=(A.map (eval x)).mulVec (fun l => eval x (u l)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct,map_sum,map_mul,Matrix.map_apply]

private theorem eval_adj_mulVec0203 (A : Matrix N N (Poly0203 σ K))
    (u : N → Poly0203 σ K) (x : σ → K) :
    (fun i => eval x (A.adjugate.mulVec u i)) =
      (A.map (eval x)).adjugate.mulVec (fun l => eval x (u l)) := by
  rw [eval_mulVec0203]
  change ((eval x).mapMatrix A.adjugate).mulVec _ =
    (Matrix.adjugate ((eval x).mapMatrix A)).mulVec _
  rw [RingHom.map_adjugate]

/-- Polynomial projection readback on the same original coordinate
tuple, up to the actual nonzero top determinant. -/
theorem pivot_numerator_readback0203 (A : Matrix N N (Poly0203 σ K))
    (B : Matrix T N (Poly0203 σ K))
    (u : (N → Poly0203 σ K) × (T → Poly0203 σ K)) (x : σ → K)
    (h : (A.map (eval x)).det≠0) :
    (fun t => eval x (pivotQuotientNumerator0203 A B u t)) =
      (A.map (eval x)).det • normalizedQuot0203 (pivotTopEqv0203 (A.map (eval x)) h)
        (B.map (eval x)).mulVecLin ((fun n => eval x (u.1 n)), (fun t => eval x (u.2 t))) := by
  funext t
  unfold pivotQuotientNumerator0203
  rw [map_sub,map_mul,pivot_det_eval0203]
  have hB := congrFun (eval_mulVec0203 B (A.adjugate.mulVec u.1) x) t
  rw [hB,eval_adj_mulVec0203,adjugate_eval_multiplier0203 _ h,Matrix.mulVec_smul]
  simp only [normalized_quot_apply0203,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    Matrix.mulVecLin_apply]

#print axioms pivot_det_eval0203
#print axioms genuine_pivot_open0203
#print axioms pivot_mulVecLin_bijective0203
#print axioms pivot_numerator_readback0203

end RectangularH3.X2
