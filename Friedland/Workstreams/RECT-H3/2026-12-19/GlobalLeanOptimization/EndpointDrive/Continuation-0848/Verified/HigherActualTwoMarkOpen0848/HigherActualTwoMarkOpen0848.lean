import HigherIndependentRawTwoMark
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine.Literal Matrix Module MvPolynomial

/-- Pull the physical two-mark comparison back to the actual pair parameters.
This is a principal open on the same original variables, not a determinant
in a separately sampled quotient. A second guard can be intersected only
after it is brought to this very ring and shown nonzero. -/
theorem higher_two_mark_open_on_raw_pairs
    {a b r E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hroom : 2+(a-2)*(b-2) ≤ r) (hrE : r+E=a*b) :
    let Z := (Fin r × Fin a) ⊕ (Fin r × Fin b)
    ∃ (marks : Bool ↪ Fin r) (Q : MvPolynomial Z ℂ), Q ≠ 0 ∧
      ∀ v : Z → ℂ, eval v Q ≠ 0 →
        Function.Injective (higherRawTwoMark
          (fun i j => v (.inl (i,j))) (fun i j => v (.inr (i,j))) marks).mulVec := by
  classical
  dsimp only
  obtain ⟨x,y,s,_,hinj⟩ := higher_raw_two_mark_witness ha hb hroom hrE
  let Z := (Fin r × Fin a) ⊕ (Fin r × Fin b)
  let A := higherRawTwoMark x y s
  let n := Fintype.card (Fin a × Fin b)
  have hrank : A.rank = n := (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_pi ℂ)
  obtain ⟨I',J',hJ',er,ec,hdet⟩ := actual_matrix_rank_coordinate_pivot A n hrank
  let ri (i : Fin n) := er (.inl i)
  let cj (i : Fin n) := ec (.inl i)
  let P := higherRawTwoMark (fun i j => (X (.inl (i,j)) : MvPolynomial Z ℂ))
    (fun i j => X (.inr (i,j))) s
  let Q := (P.submatrix ri cj).det
  have hread (v : Z → ℂ) :
      eval v Q =
        (((higherRawTwoMark (fun i j => v (.inl (i,j))) (fun i j => v (.inr (i,j))) s).submatrix ri cj)).det := by
    unfold Q
    rw [(eval v).map_det]
    change ((P.map (eval v)).submatrix ri cj).det = _
    rw [higher_raw_two_mark_map]
    simp only [eval_X]
  let v₀ : Z → ℂ := Sum.elim (fun z => x z.1 z.2) (fun z => y z.1 z.2)
  have hv : eval v₀ Q ≠ 0 := by
    rw [hread]
    exact hdet
  refine ⟨s,Q,fun h => hv (by rw [h,map_zero]),?_⟩
  intro v h
  let A' := higherRawTwoMark (fun i j => v (.inl (i,j))) (fun i j => v (.inr (i,j))) s
  have hdet' : (A'.submatrix ri cj).det ≠ 0 := hread v ▸ h
  have hr := Matrix.rank_submatrix_le A' ri cj
  rw [Matrix.rank_of_det_ne_zero hdet',Fintype.card_fin] at hr
  have hDim : finrank ℂ (Fin a × Fin b → ℂ) = n := Module.finrank_pi ℂ
  have hker := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
  change A'.rank + finrank ℂ (LinearMap.ker A'.mulVecLin) = _ at hker
  rw [hDim] at hker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega :
    finrank ℂ (LinearMap.ker A'.mulVecLin) = 0))

#print axioms higher_two_mark_open_on_raw_pairs
end RectangularH3.LowDeficit
