import SharedSpineActualSupportCurvesFromMax
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.RingTheory.MvPolynomial.Basic

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

/-- Original local restriction over the very same raw polynomial
coordinate ring, including the chosen polynomial normal numerators. -/
noncomputable def actual_support_restrict_poly
    {Z I : Type*} {a b c : ℕ} (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ) (ρ : I → Vel a b) :
    Matrix I (Fin c) (MvPolynomial Z ℂ) :=
  fun i k => ∑ p : Fin a, ∑ q : Fin b, N (p,q,k) *
    (MvPolynomial.C ((ρ i).1 p) * y q + x p * MvPolynomial.C ((ρ i).2 q))

theorem actual_support_restrict_poly_eval
    {Z I : Type*} {a b c : ℕ} (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (ρ : I → Vel a b) (v : Z → ℂ) :
    (actual_support_restrict_poly N x y ρ).map (MvPolynomial.eval v) =
      actual_static_support_restriction (fun i => eval v (N i))
        (fun p => eval v (x p)) (fun q => eval v (y q)) ρ := by
  ext i k
  simp [actual_support_restrict_poly,actual_static_support_restriction,pairD]

/-- A literal local-rank witness gives a nonzero guard in the same raw
configuration ring, with a fixed original row/column submatrix. Its
evaluation directly yields the moving-support base pivot. -/
theorem actual_support_minor_polynomial_guard
    {Z I : Type} [Fintype I] {a b c w : ℕ}
    (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (ρ : I → Vel a b) (v₀ : Z → ℂ)
    (hw : (actual_static_support_restriction (fun i => eval v₀ (N i))
        (fun p => eval v₀ (x p)) (fun q => eval v₀ (y q)) ρ).rank = w) :
    ∃ (n q : Type) (_ : Fintype q) (er : Fin w ⊕ n ≃ I) (ec : Fin w ⊕ q ≃ Fin c)
      (G : MvPolynomial Z ℂ),
      G ≠ 0 ∧ eval v₀ G ≠ 0 ∧ ∀ v : Z → ℂ, eval v G =
        ((actual_static_support_restriction (fun i => eval v (N i))
          (fun p => eval v (x p)) (fun q => eval v (y q)) ρ).submatrix
            (fun i => er (.inl i)) (fun j => ec (.inl j))).det := by
  classical
  obtain ⟨n,q,hq,er,ec,h⟩ := actual_matrix_rank_coordinate_pivot _ w hw
  let A := actual_support_restrict_poly N x y ρ
  let B := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))
  let G := B.det
  have hEval (v : Z → ℂ) : eval v G =
        ((actual_static_support_restriction (fun i => eval v (N i))
          (fun p => eval v (x p)) (fun q => eval v (y q)) ρ).submatrix
            (fun i => er (.inl i)) (fun j => ec (.inl j))).det := by
    rw [← actual_support_restrict_poly_eval]
    exact (MvPolynomial.eval v).map_det B
  have hG : eval v₀ G ≠ 0 := hEval v₀ ▸ h
  exact ⟨n,q,hq,er,ec,G,fun hg => hG (by rw [hg,map_zero]),hG,hEval⟩

#print axioms actual_support_minor_polynomial_guard
end RectangularH3.SharedSpine.Literal
