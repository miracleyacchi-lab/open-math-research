import SharedSpinePivotSectionBase

namespace RectangularH3.SharedSpine
open Matrix Polynomial

/-- The fixed polynomial pivot extends the prescribed base normal in the
original (unreindexed) rows and columns. B,C,D,E are required to be the
blocks of that exact polynomial constraint matrix. -/
theorem fixed_pivot_section_original_indices
    {I J p u q : Type*} [Fintype J] [Fintype p] [DecidableEq p] [Fintype q]
    (A : Matrix I J ℂ[X]) (er : p ⊕ u ≃ I) (ec : p ⊕ q ≃ J)
    (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
    (D : Matrix u p ℂ[X]) (E : Matrix u q ℂ[X])
    (hblock : A.submatrix er ec = Matrix.fromBlocks B C D E)
    (hminor : ∀ i j, (Matrix.fromBlocks B
      (fun k (_ : Unit) => C k j)
      (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j)).det = 0)
    (hB : (B.map (Polynomial.evalRingHom 0)).det ≠ 0)
    (N0 : J → ℂ) (hN0 : A.map (Polynomial.evalRingHom 0) *ᵥ N0 = 0) :
    ∃ N : J → ℂ[X], A *ᵥ N = 0 ∧ ∀ i, (N i).eval 0 = N0 i := by
  classical
  let ev := Polynomial.evalRingHom (0:ℂ)
  let B0 := B.map ev
  let C0 := C.map ev
  let D0 := D.map ev
  let E0 := E.map ev
  let x₀ : p → ℂ := fun i => N0 (ec (Sum.inl i))
  let z₀ : q → ℂ := fun i => N0 (ec (Sum.inr i))
  have hBeval : ev B.det = B0.det := ev.map_det B
  have hBpoly : B.det ≠ 0 := by
    intro h
    apply hB
    change B0.det = 0
    rw [← hBeval,h,map_zero]
  have hschur := all_bordered_adjugate_relation B C D E hBpoly hminor
  have hblock0 : (A.map ev).submatrix er ec = Matrix.fromBlocks B0 C0 D0 E0 := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> exact congrArg ev (congrFun (congrFun hblock _) _)
  have htop : B0 *ᵥ x₀ + C0 *ᵥ z₀ = 0 := by
    have H := Matrix.submatrix_mulVec_equiv (A.map ev) (N0 ∘ ec) er ec
    rw [hblock0, Matrix.fromBlocks_mulVec] at H
    have hcomp : (N0 ∘ ec) ∘ ec.symm = N0 := by
      funext i
      exact congrArg N0 (ec.apply_symm_apply i)
    rw [hcomp,hN0] at H
    funext i
    exact congrFun H (Sum.inl i)
  let y₀ : q → ℂ := B0.det⁻¹ • z₀
  let y : q → ℂ[X] := Polynomial.C ∘ y₀
  let x : p → ℂ[X] := -(B.adjugate *ᵥ (C *ᵥ y))
  let z : q → ℂ[X] := B.det • y
  let N : J → ℂ[X] := (Sum.elim x z) ∘ ec.symm
  have H := pivot_kernel_section B C D E hschur y
  change (B *ᵥ x + C *ᵥ z = 0) ∧ (D *ᵥ x + E *ᵥ z = 0) at H
  have hbase := pivot_section_reads_base B0 C0 hB x₀ z₀ htop
  change (-(B0.adjugate *ᵥ (C0 *ᵥ y₀)) = x₀) ∧ (B0.det • y₀ = z₀) at hbase
  have hyEval : ev ∘ y = y₀ := by funext i; exact Polynomial.eval_C
  have hxEval (i : p) : ev (x i) = x₀ i := by
    have hC : ev ∘ (C *ᵥ y) = C0 *ᵥ y₀ := by
      funext j
      rw [Function.comp_apply,ev.map_mulVec,hyEval]
    calc
      _ = -((B.adjugate.map ev) *ᵥ (C0 *ᵥ y₀)) i := by
        change ev (-(B.adjugate *ᵥ (C *ᵥ y)) i) = _
        rw [map_neg,ev.map_mulVec,hC]
      _ = _ := by
        rw [show B.adjugate.map ev = B0.adjugate from ev.map_adjugate B]
        exact congrFun hbase.1 i
  have hzEval (i : q) : ev (z i) = z₀ i := by
    have h := congrFun hbase.2 i
    change B0.det * y₀ i = z₀ i at h
    change ev (B.det * y i) = z₀ i
    rw [map_mul,hBeval,show ev (y i)=y₀ i from congrFun hyEval i]
    exact h
  refine ⟨N,?_,?_⟩
  · have hA := Matrix.submatrix_mulVec_equiv A (Sum.elim x z) er ec
    rw [hblock,Matrix.fromBlocks_mulVec] at hA
    change Sum.elim (B *ᵥ x+C *ᵥ z) (D *ᵥ x+E *ᵥ z) = (A *ᵥ N) ∘ er at hA
    rw [H.1,H.2] at hA
    funext i
    have hi := congrFun hA (er.symm i)
    have h0 : Sum.elim (0 : p → ℂ[X]) (0 : u → ℂ[X]) (er.symm i) = 0 := by
      cases er.symm i <;> rfl
    rw [h0] at hi
    change (A *ᵥ N) i = 0
    simpa only [Function.comp_apply, er.apply_symm_apply] using hi.symm
  · intro i
    obtain ⟨j,rfl⟩ := ec.surjective i
    change ev (Sum.elim x z (ec.symm (ec j))) = N0 (ec j)
    rw [ec.symm_apply_apply]
    cases j with
    | inl i => exact hxEval i
    | inr i => exact hzEval i

#print axioms fixed_pivot_section_original_indices
end RectangularH3.SharedSpine
