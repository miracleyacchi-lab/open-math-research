import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import SharedSpineActualMatrixCoordinatePivot
import SharedSpineLiteralPivotKernel
import SharedSpineFixedPivotMinors

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Polynomial
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
noncomputable section

/-- On the actual rank-maximal curve, every kernel basis section at
the same base point is extended by the real coordinate pivot.  One
polynomial guard suffices for the span equality of the entire frame.
This is used for the actual S_i(t) and Z(t)=ker S(t)^T, not to posit
a separately moving enlarged flag. -/
theorem paper_polynomial_kernel_frame1442
    {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ[X])
    (hMax : ∀ t : ℂ, (A.map (Polynomial.evalRingHom t)).rank≤
      (A.map (Polynomial.evalRingHom 0)).rank) :
    let K := LinearMap.ker (A.map (Polynomial.evalRingHom 0)).mulVecLin
    ∃ (N : Matrix J (Fin (finrank ℂ K)) ℂ[X]) (guard : ℂ[X]),
      guard.eval 0≠0 ∧
      (∀ t : ℂ, LinearMap.range (N.map (Polynomial.evalRingHom t)).mulVecLin ≤
        LinearMap.ker (A.map (Polynomial.evalRingHom t)).mulVecLin) ∧
      ∀ t : ℂ, guard.eval t≠0 →
      LinearMap.range (N.map (Polynomial.evalRingHom t)).mulVecLin =
        LinearMap.ker (A.map (Polynomial.evalRingHom t)).mulVecLin ∧
      (N.map (Polynomial.evalRingHom t)).rank=finrank ℂ K := by
  classical
  dsimp only
  let A₀ := A.map (Polynomial.evalRingHom 0)
  let K := LinearMap.ker A₀.mulVecLin
  let b := Module.finBasis ℂ K
  obtain ⟨I',J',hJ',er,ec,hPivot⟩ := actual_matrix_rank_coordinate_pivot A₀ A₀.rank rfl
  let _ : Fintype J' := hJ'
  let B := A.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  let C := A.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inr j))
  let D := A.submatrix (fun i=>er (.inr i)) (fun j=>ec (.inl j))
  let F := A.submatrix (fun i=>er (.inr i)) (fun j=>ec (.inr j))
  have hblock : A.submatrix er ec=Matrix.fromBlocks B C D F := by
    ext (i|i) (j|j) <;> rfl
  have hr (t : ℂ) (_ : t∈Set.univ) :
      (A.map (Polynomial.evalRingHom t)).rank≤Fintype.card (Fin A₀.rank) := by
    rw [Fintype.card_fin]
    exact hMax t
  have hm := bordered_minors_zero_of_infinite_rank_bound A er ec B C D F hblock
    Set.univ Set.infinite_univ hr
  have hB : (B.map (Polynomial.evalRingHom 0)).det≠0 := hPivot
  have hsection (j : Fin (finrank ℂ K)) : ∃ N : J→ℂ[X],
      A *ᵥ N=0 ∧ ∀ i,(N i).eval 0=(b j).val i :=
    fixed_pivot_section_original_indices A er ec B C D F hblock hm hB
      (b j).val (LinearMap.mem_ker.mp (b j).property)
  choose v hv hv0 using hsection
  let N : Matrix J (Fin (finrank ℂ K)) ℂ[X] := fun i j=>v j i
  let N₀ := N.map (Polynomial.evalRingHom 0)
  have hcol : N₀.col=K.subtype ∘ b := by
    funext j i
    exact hv0 j i
  have hN₀ : LinearMap.range N₀.mulVecLin=K := by
    rw [Matrix.range_mulVecLin,hcol,Set.range_comp,←Submodule.map_span,b.span_eq,
      Submodule.map_top,Submodule.range_subtype]
  have hNrank : N₀.rank=finrank ℂ K := by
    rw [show N₀.rank=finrank ℂ (LinearMap.range N₀.mulVecLin) from rfl,hN₀]
  obtain ⟨U',V',hV',erN,ecN,hPN⟩ := actual_matrix_rank_coordinate_pivot N₀ (finrank ℂ K) hNrank
  let Dn := N.submatrix (fun i=>erN (.inl i)) (fun j=>ecN (.inl j))
  let guard := B.det*Dn.det
  have hdA (t : ℂ) : B.det.eval t=
      (((A.map (Polynomial.evalRingHom t)).submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))).det) :=
    (Polynomial.evalRingHom t).map_det B
  have hdN (t : ℂ) : Dn.det.eval t=
      (((N.map (Polynomial.evalRingHom t)).submatrix (fun i=>erN (.inl i)) (fun j=>ecN (.inl j))).det) :=
    (Polynomial.evalRingHom t).map_det Dn
  have hguard : guard.eval 0≠0 := by
    rw [show guard=B.det*Dn.det from rfl,Polynomial.eval_mul,hdA,hdN]
    exact mul_ne_zero hPivot hPN
  have hIncl (t : ℂ) : LinearMap.range (N.map (Polynomial.evalRingHom t)).mulVecLin≤
      LinearMap.ker (A.map (Polynomial.evalRingHom t)).mulVecLin := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have he := congrArg (fun p=>p.eval t) (congrFun (hv j) i)
    change ((A *ᵥ v j) i).eval t=(0 : ℂ[X]).eval t at he
    rw [Polynomial.eval_zero] at he
    exact ((Polynomial.evalRingHom t).map_mulVec A (v j) i).symm.trans he
  refine ⟨N,guard,hguard,hIncl,?_⟩
  intro t ht
  have hA : (A.map (Polynomial.evalRingHom t)).rank=A₀.rank := by
    have h : B.det.eval t≠0 := by
      intro h
      exact ht (by simp [guard,Polynomial.eval_mul,h])
    rw [hdA] at h
    have hr := Matrix.rank_submatrix_le (A.map (Polynomial.evalRingHom t))
      (fun i=>er (.inl i)) (fun j=>ec (.inl j))
    rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at hr
    exact le_antisymm (hMax t) hr
  have hN : (N.map (Polynomial.evalRingHom t)).rank=finrank ℂ K := by
    have h : Dn.det.eval t≠0 := by
      intro h
      exact ht (by simp [guard,Polynomial.eval_mul,h])
    rw [hdN] at h
    have hr := Matrix.rank_submatrix_le (N.map (Polynomial.evalRingHom t))
      (fun i=>erN (.inl i)) (fun j=>ecN (.inl j))
    rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at hr
    have hu := Matrix.rank_le_card_width (N.map (Polynomial.evalRingHom t))
    rw [Fintype.card_fin] at hu
    exact le_antisymm hu hr
  refine ⟨Submodule.eq_of_le_of_finrank_eq (hIncl t) ?_,hN⟩
  have hdim := ((A.map (Polynomial.evalRingHom t)).mulVecLin).finrank_range_add_finrank_ker
  have hdim0 := A₀.mulVecLin.finrank_range_add_finrank_ker
  change (A.map (Polynomial.evalRingHom t)).rank+finrank ℂ (LinearMap.ker (A.map (Polynomial.evalRingHom t)).mulVecLin)=_ at hdim
  change A₀.rank+finrank ℂ K=_ at hdim0
  change (N.map (Polynomial.evalRingHom t)).rank=_
  omega

#print axioms paper_polynomial_kernel_frame1442
end
end RectangularH3.PaperPencil
