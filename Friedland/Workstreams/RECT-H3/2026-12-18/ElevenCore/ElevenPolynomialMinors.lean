import ElevenCommonOpen

namespace RectangularH3.ElevenCore

/-- A polynomial matrix with a nonsingular specialization has a
nonzero determinant polynomial. -/
theorem determinant_polynomial_nonzero
    {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (x : σ → K)
    (hx : (A.map (MvPolynomial.eval x)).det ≠ 0) :
    A.det ≠ 0 := by
  intro h
  apply hx
  rw [← RingHom.map_det, h, map_zero]

/-- Different square minors may have different sizes. The determinant
polynomials nevertheless belong to the same parameter ring. -/
theorem simultaneous_matrix_specialization
    {K σ J : Type*} [Field K] [Infinite K] [Fintype J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (A : ∀ j, Matrix (ι j) (ι j) (MvPolynomial σ K))
    (h : ∀ j, ∃ x : σ → K, ((A j).map (MvPolynomial.eval x)).det ≠ 0) :
    ∃ x : σ → K, ∀ j, ((A j).map (MvPolynomial.eval x)).det ≠ 0 := by
  classical
  let p := (Finset.univ.toList : List J).map (fun j => (A j).det)
  have hp : ∀ q ∈ p, q ≠ 0 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,hx⟩ := h j
    exact determinant_polynomial_nonzero (A j) x hx
  obtain ⟨x,hx⟩ := common_polynomial_point p hp
  refine ⟨x,?_⟩
  intro j
  rw [← RingHom.map_det]
  apply hx
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

#print axioms determinant_polynomial_nonzero
#print axioms simultaneous_matrix_specialization

end RectangularH3.ElevenCore
