import ResearchVerification.Friedland.BoundedGrid

/-! Generic polynomial specialization away from zero.  The torus
matrix is normalized to a polynomial matrix with an invertible
constant specialization, avoiding any leading-term calculation.
Uncompiled candidate; no added axioms. -/
namespace ResearchVerification.Friedland.SquareH2.PolynomialSpecialization

open Matrix MvPolynomial

theorem exists_nonzero_parameter {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial Unit ℂ))
    (h0 : (M.map (eval (fun _ : Unit => (0 : ℂ)))).det ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ (M.map (eval (fun _ : Unit => t))).det ≠ 0 := by
  have hdet : M.det ≠ 0 := by
    intro h
    apply h0
    rw [← RingHom.map_det, RingHom.mapMatrix_apply, h, map_zero]
  let Q : MvPolynomial Unit ℂ := X () * M.det
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) hdet
  obtain ⟨v,hv⟩ := BoundedGrid.Grid.nonvanishing Q Q.totalDegree hQ le_rfl
  let t : ℂ := (v ()).val
  have he : (fun i : Unit => ((v i).val : ℂ)) = (fun _ => t) := by
    funext i
    cases i
    rfl
  rw [he] at hv
  have hh : t * (M.map (eval (fun _ : Unit => t))).det ≠ 0 := by
    simpa only [Q,map_mul,eval_X,RingHom.map_det,RingHom.mapMatrix_apply] using hv
  exact ⟨t,fun ht => hh (by rw [ht,zero_mul]),
    fun ht => hh (by rw [ht,mul_zero])⟩

#print axioms exists_nonzero_parameter
end ResearchVerification.Friedland.SquareH2.PolynomialSpecialization
