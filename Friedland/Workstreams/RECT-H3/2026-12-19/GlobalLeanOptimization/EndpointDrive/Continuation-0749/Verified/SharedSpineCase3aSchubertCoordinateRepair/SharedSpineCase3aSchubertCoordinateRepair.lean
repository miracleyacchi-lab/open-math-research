import SharedSpineSchubertSimultaneousPullback
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial

/-- After selecting the physical point, a coordinate map nontrivial on Q
may be replaced by an invertible one on the very same frames. Only the
coordinate matrix moves; the actual kernel spaces and mark labels do not. -/
theorem actual_case3a_schubert_invertible_coordinates
    {I E F : Type} [Fintype E] [DecidableEq E]
    (A : I → Matrix E F ℂ) (Q : MvPolynomial (I × E × F) ℂ)
    (C : Matrix E E ℂ) (hC : eval (fun t => (C * A t.1) t.2.1 t.2.2) Q ≠ 0) :
    ∃ B : Matrix E E ℂ, B.det ≠ 0 ∧ eval (fun t => (B * A t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let W : Matrix E E (MvPolynomial (E × E) ℂ) := fun i j => MvPolynomial.X (i,j)
  let Z : MvPolynomial (E × E) ℂ := aeval (fun t : I × E × F => (W * (A t.1).map (MvPolynomial.C : ℂ →+* MvPolynomial (E × E) ℂ)) t.2.1 t.2.2) Q
  have hw (v : E × E → ℂ) : W.map (eval v) = Matrix.of (fun i j => v (i,j)) := by
    ext i j
    exact MvPolynomial.eval_X _
  have hEval (v : E × E → ℂ) : eval v Z =
      eval (fun t => (Matrix.of (fun i j => v (i,j)) * A t.1) t.2.1 t.2.2) Q := by
    change aeval v (aeval (fun t : I × E × F =>
      (W * (A t.1).map (MvPolynomial.C : ℂ →+* MvPolynomial (E × E) ℂ)) t.2.1 t.2.2) Q) =
      aeval (fun t => (Matrix.of (fun i j => v (i,j)) * A t.1) t.2.1 t.2.2) Q
    rw [comp_aeval_apply]
    have hfun : (fun t : I × E × F => aeval v
      ((W * (A t.1).map (MvPolynomial.C : ℂ →+* MvPolynomial (E × E) ℂ)) t.2.1 t.2.2)) =
      (fun t : I × E × F => (Matrix.of (fun i j => v (i,j)) * A t.1) t.2.1 t.2.2) := by
      funext t
      have hm : (W * (A t.1).map MvPolynomial.C).map (eval v) =
          Matrix.of (fun i j => v (i,j)) * A t.1 := by
        rw [Matrix.map_mul,hw]
        congr 1
        ext i j
        exact MvPolynomial.eval_C _
      exact congrFun (congrFun hm t.2.1) t.2.2
    rw [hfun]
  have hZ : Z ≠ 0 := by
    have hv := hEval (fun ij => C ij.1 ij.2)
    intro h
    change eval _ Z = eval (fun t => (C * A t.1) t.2.1 t.2.2) Q at hv
    exact hC (by simpa only [h,map_zero] using hv.symm)
  have hdet (v : E × E → ℂ) : eval v W.det =
      (Matrix.of (fun i j => v (i,j))).det := by
    rw [(eval v).map_det]
    change (W.map (eval v)).det = _
    rw [hw]
  have hn : W.det ≠ 0 := by
    intro h
    have ho := hdet (fun ij => (1 : Matrix E E ℂ) ij.1 ij.2)
    change eval _ W.det = (1 : Matrix E E ℂ).det at ho
    have hl : (1 : ℂ) = 0 := by simpa only [h,map_zero,Matrix.det_one] using ho.symm
    exact one_ne_zero hl
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hex : ∃ v : E × E → ℂ, eval v (W.det * Z) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hn hZ (MvPolynomial.funext fun v => (h v).trans (map_zero _).symm)
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,hdet,hEval] at hv
  exact ⟨_,left_ne_zero_of_mul hv,right_ne_zero_of_mul hv⟩

#print axioms actual_case3a_schubert_invertible_coordinates
end RectangularH3.SharedSpine.Literal
