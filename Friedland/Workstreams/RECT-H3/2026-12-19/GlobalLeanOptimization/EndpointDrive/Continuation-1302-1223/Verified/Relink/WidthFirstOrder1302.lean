import WidthGlueExit1140
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- V24 §5.6: a literal kernel-column correction. No derivative-rank
shortcut is used: scale the kernel columns by the nonzero parameter
inverse, and select the nonzero determinant on the same scalar line. -/
theorem first_order_surjective1302 {I J K H : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    (M N : Matrix I J ℂ) (U : Matrix J K ℂ) (V : Matrix J H ℂ)
    (hK : M*V=0)
    (hR : Function.Surjective (Matrix.fromCols (M*U) (N*V)).mulVec) :
    ∃ t : ℂ, t≠0 ∧ Function.Surjective (M+t•N).mulVec := by
  classical
  let P : Matrix I (K⊕H) (MvPolynomial Unit ℂ) :=
    Matrix.fromCols ((M*U).map (C : ℂ→+*MvPolynomial Unit ℂ) + (X () : MvPolynomial Unit ℂ) • (N*U).map (C : ℂ→+*MvPolynomial Unit ℂ))
      ((N*V).map (C : ℂ→+*MvPolynomial Unit ℂ))
  have hPe (x : Unit→ℂ) : P.map (eval x) =
      Matrix.fromCols ((M+x ()•N)*U) (N*V) := by
    rw [Matrix.add_mul,Matrix.smul_mul]
    ext i (j|j) <;> simp only [P,Matrix.map_apply,Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      map_add,map_mul,eval_C,eval_X]
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hR
  let p := (P*R.map (C : ℂ→+*MvPolynomial Unit ℂ)).det
  have hEval (x : Unit→ℂ) : eval x p = (P.map (eval x)*R).det := by
    have hB : (R.map (C : ℂ→+*MvPolynomial Unit ℂ)).map (eval x)=R := by
      ext i j
      simp [Matrix.map_apply]
    dsimp only [p]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hB]
  have hp : p≠0 := by
    intro hn
    have hh : eval (fun _=>0) p=1 := by
      rw [hEval,hPe,zero_smul,add_zero,hR,Matrix.det_one]
    rw [hn,map_zero] at hh
    exact zero_ne_one hh
  let Q : MvPolynomial Unit ℂ := X () * p
  have hQ : Q≠0 := mul_ne_zero (X_ne_zero ()) hp
  obtain ⟨v,hv⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing Q Q.totalDegree hQ le_rfl
  let x : Unit→ℂ := fun i => (v i).val
  have hx : eval x Q≠0 := hv
  change eval x (X ()*p)≠0 at hx
  rw [map_mul,eval_X] at hx
  have hδ : x ()≠0 := (mul_ne_zero_iff.mp hx).1
  have hd : eval x p≠0 := (mul_ne_zero_iff.mp hx).2
  rw [hEval] at hd
  have hs : Function.Surjective (P.map (eval x)*R).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  let W := Matrix.fromCols U ((x ())⁻¹•V)
  have hW : (M+x ()•N)*W=P.map (eval x) := by
    rw [hPe]
    dsimp only[W]
    have hMV : (M+x ()•N)*V=x ()•(N*V) := by
      rw [Matrix.add_mul,Matrix.smul_mul,hK,zero_add]
    rw [Matrix.mul_fromCols,Matrix.mul_smul,hMV,smul_smul,inv_mul_cancel₀ hδ,one_smul]
  refine ⟨x (),hδ,?_⟩
  intro y
  obtain ⟨q,hq⟩ := hs y
  refine ⟨W.mulVec (R.mulVec q),?_⟩
  rw [Matrix.mulVec_mulVec,hW,Matrix.mulVec_mulVec,hq]

#print axioms first_order_surjective1302
end RectangularH3.WidthStep
