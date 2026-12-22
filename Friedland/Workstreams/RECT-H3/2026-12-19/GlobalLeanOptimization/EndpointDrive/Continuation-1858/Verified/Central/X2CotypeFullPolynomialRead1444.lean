import X2CotypeFullOutSource1444
import X2CotypeBasicSlopeClear1419
import X2CotypeTargetAction1419
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped BigOperators

variable {K σ B T N A D U E V₁ V₂ V₃ : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]

local notation "F" => (B ⊕ T)
local notation "R" => MvPolynomial σ K

/-- The actual cofactor-polynomial frame on the same raw ring as its target
generator rows and original basic slope polynomials. -/
noncomputable def x2CotypeFullPolynomialFrame1444
    (s : B → R) (a : R)
    (W : Matrix F A R) (WP : Matrix A D R) (Sout : Matrix F U R) (Srest : Matrix F E R)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ R) (Out : Matrix N V₂ R) (Own : Matrix N V₃ R)
    (X : Matrix V₁ A R) (Y : Matrix V₂ (D ⊕ U) R) (Z : Matrix V₃ E R) : Matrix N F R :=
  (fromCols (Next*X) (fromCols (Out*Y) (Own*Z))).submatrix id e *
    ((cotypeFullOutSource1444 W WP (cotypeBasicCleared1419 s a) Sout Srest).submatrix id e).adjugate

omit [Fintype T] [DecidableEq T] in
theorem x2_cotype_basic_cleared_eval1444
    (s : B → R) (a : R) (x : σ → K) (i : F) :
    eval x (cotypeBasicCleared1419 s a i) =
      cotypeBasicCleared1419 (eval x ∘ s) (eval x a) i := by
  rcases i with (i|i)
  · change eval x (∏ j ∈ Finset.univ.erase i, (s j-a)) = _
    simp [cotypeBasicCleared1419, map_prod, map_sub]
  · change eval x (cotypeBasicDelta1419 s a) = _
    simp [cotypeBasicCleared1419,cotypeBasicDelta1419,map_prod,map_sub]

private theorem cotype_submatrix_eval1444 {I J I' J' : Type*} (M : Matrix I J R)
    (i : I' → I) (j : J' → J) (x : σ → K) :
    (M.submatrix i j).map (eval x) = (M.map (eval x)).submatrix i j := rfl

theorem x2_cotype_full_polynomial_frame_read1444
    (s : B → R) (a : R)
    (W : Matrix F A R) (WP : Matrix A D R) (Sout : Matrix F U R) (Srest : Matrix F E R)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ R) (Out : Matrix N V₂ R) (Own : Matrix N V₃ R)
    (X : Matrix V₁ A R) (Y : Matrix V₂ (D ⊕ U) R) (Z : Matrix V₃ E R)
    (x : σ → K) :
    (x2CotypeFullPolynomialFrame1444 s a W WP Sout Srest e Next Out Own X Y Z).map (eval x) =
    (cotypeTarget1419 (Next.map (eval x)) (Out.map (eval x)) (Own.map (eval x))
      (X.map (eval x)) (Y.map (eval x)) (Z.map (eval x))).submatrix id e *
    ((cotypeFullOutSource1444 (W.map (eval x)) (WP.map (eval x))
      (cotypeBasicCleared1419 (eval x ∘ s) (eval x a)) (Sout.map (eval x)) (Srest.map (eval x))).submatrix id e).adjugate := by
  unfold x2CotypeFullPolynomialFrame1444 cotypeTarget1419 cotypeFullOutSource1444
  have hadj (M : Matrix F F R) : M.adjugate.map (eval x) = (M.map (eval x)).adjugate := by
    simpa only [RingHom.mapMatrix_apply] using (eval x).map_adjugate M
  rw [Matrix.map_mul (f := eval x),hadj]
  simp only [cotype_submatrix_eval1444,Matrix.fromCols_map,
    Matrix.map_mul (f := eval x), Matrix.diagonal_map, map_zero,
    x2_cotype_basic_cleared_eval1444]

#print axioms x2_cotype_basic_cleared_eval1444
#print axioms x2_cotype_full_polynomial_frame_read1444
end RectangularH3.X2
