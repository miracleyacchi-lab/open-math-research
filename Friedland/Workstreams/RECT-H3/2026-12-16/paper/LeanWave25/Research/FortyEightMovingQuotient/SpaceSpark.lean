import ContactOpen

/-! The generic rank argument needs only one full-rank list. The outside
    row family may transform by a change of relation basis as well as a
    permutation of labels. Rank on every ordered subset is then a single
    simultaneous principal open, not a postulated general position. -/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial
variable {N ρ : ℕ} {σ K : Type*} [Field K]

def RowTransport (C : Matrix (Fin N) (Fin ρ) (MvPolynomial σ K))
    (z : σ → K) : Prop :=
  ∀ s t : Fin ρ ↪ Fin N, ∃ (z' : σ → K) (B : Matrix (Fin ρ) (Fin ρ) K),
    IsUnit B ∧ (C.map (eval z')).submatrix t id = (C.map (eval z)).submatrix s id * B

theorem transported_generic_spark (C : Matrix (Fin N) (Fin ρ) (MvPolynomial σ K))
    (z : σ → K) (h : RowTransport C z)
    (s : Fin ρ ↪ Fin N) (hs : ((C.map (eval z)).submatrix s id).det ≠ 0) :
    Contact.Generic (fun u => ∀ t : Fin ρ ↪ Fin N,
      ((C.map (eval u)).submatrix t id).det ≠ 0) := by
  classical
  apply Contact.generic_forall
  intro t
  have ev (u : σ → K) :
      eval u (C.submatrix t id).det = ((C.map (eval u)).submatrix t id).det := by
    rw [RingHom.map_det]
    rfl
  refine ⟨(C.submatrix t id).det,?_,fun u hu he => hu ((ev u).trans he)⟩
  obtain ⟨z',B,hB,hperm⟩ := h s t
  have nz : eval z' (C.submatrix t id).det ≠ 0 := by
    rw [ev,hperm,Matrix.det_mul]
    exact mul_ne_zero hs (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hB))
  intro he
  exact nz (by rw [he,map_zero])

#print axioms transported_generic_spark
end RectangularH3.FortyEight
