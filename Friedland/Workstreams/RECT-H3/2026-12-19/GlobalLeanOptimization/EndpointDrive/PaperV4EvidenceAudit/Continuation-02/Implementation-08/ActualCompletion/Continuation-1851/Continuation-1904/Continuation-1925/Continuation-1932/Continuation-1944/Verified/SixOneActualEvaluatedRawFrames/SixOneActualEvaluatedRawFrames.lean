import SixOneSourceSharedThird
import SixOneActualExteriorThirdLift
import SixOneCommonOwnerChart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
noncomputable section

theorem physicalKernelBasis_from_matrix_layout {B I L : Type*}
    [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]
    (F : Matrix B B ℂ) (hf : F.det ≠ 0) (E : I ⊕ L ≃ B) :
    let Q := ((F⁻¹ : Matrix B B ℂ).submatrix (fun i => E (Sum.inl i)) id).mulVecLin
    ∃ Y : Basis L ℂ (LinearMap.ker Q), ∀ j, (Y j).val = F.col (E (Sum.inr j)) := by
  classical
  dsimp only
  let Q := ((F⁻¹ : Matrix B B ℂ).submatrix (fun i => E (Sum.inl i)) id).mulVecLin
  let place (v : L → ℂ) (b : B) := (E.symm b).elim (fun _ => 0) v
  have hL (v : L → ℂ) : Q (F.mulVec (place v)) = 0 := by
    funext i
    change F⁻¹.mulVec (F.mulVec (place v)) (E (Sum.inl i)) = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hf.isUnit,Matrix.one_mulVec]
    simp [place]
  let K : (L → ℂ) ≃ₗ[ℂ] LinearMap.ker Q :=
    { toFun := fun v => ⟨F.mulVec (place v),LinearMap.mem_ker.mpr (hL v)⟩
      invFun := fun x j => F⁻¹.mulVec x.val (E (Sum.inr j))
      left_inv := by
        intro v
        funext j
        change F⁻¹.mulVec (F.mulVec (place v)) (E (Sum.inr j)) = v j
        rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hf.isUnit,Matrix.one_mulVec]
        simp [place]
      right_inv := by
        intro x
        apply Subtype.ext
        change F.mulVec (place (fun j => F⁻¹.mulVec x.val (E (Sum.inr j)))) = x.val
        suffices h : place (fun j => F⁻¹.mulVec x.val (E (Sum.inr j))) = F⁻¹.mulVec x.val by
          rw [h,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hf.isUnit,Matrix.one_mulVec]
        funext b
        obtain ⟨b,rfl⟩ := E.surjective b
        cases b with
        | inr j => simp [place]
        | inl i =>
          have h := congrFun (LinearMap.mem_ker.mp x.property) i
          change F⁻¹.mulVec x.val (E (Sum.inl i)) = 0 at h
          simp [place,h]
      map_add' := by
        intro x y
        apply Subtype.ext
        change F.mulVec (place (x+y)) = F.mulVec (place x) + F.mulVec (place y)
        have h : place (x+y) = place x+place y := by
          funext b
          unfold place
          cases h : E.symm b <;> simp [h]
        rw [h,Matrix.mulVec_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        change F.mulVec (place (c • x)) = c • F.mulVec (place x)
        have h : place (c • x) = c • place x := by
          funext b
          unfold place
          cases h : E.symm b <;> simp [h]
        rw [h,Matrix.mulVec_smul] }
  refine ⟨(Pi.basisFun ℂ L).map K,?_⟩
  intro j
  simp only [Basis.map_apply,Pi.basisFun_apply]
  change F.mulVec (place (Pi.single j 1)) = _
  have he : place (Pi.single j 1) = Pi.single (E (Sum.inr j)) 1 := by
    funext b
    obtain ⟨b,rfl⟩ := E.surjective b
    cases b with
    | inl a => simp [place,E.injective.eq_iff]
    | inr a => simp [place,Pi.single_apply,E.injective.eq_iff]
  rw [he,Matrix.mulVec_single_one]

theorem sourceSharedActualThird_quotient {G B L C R T : Type*}
    [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (p : SourceSharedVar G B L C → ℂ) (g : G) (E : C ≃ R ⊕ T) (rm : R ↪ L)
    (hdet : eval p (sourceSharedThirdFrame (B:=B) g E rm).det ≠ 0) :
    let F := (sourceSharedThirdFrame (B:=B) g E rm).map (eval p)
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let S := SixOneThirdRemoved.removed (fun _ : G => Set.range rm) z g
    ∃ frame : ((C → ℂ) ⧸ S) ≃ₗ[ℂ] (T → ℂ),
      ∀ v t, frame (S.mkQ v) t = (F⁻¹.mulVec v) (E.symm (Sum.inr t)) := by
  classical
  dsimp only
  let F := (sourceSharedThirdFrame (B:=B) g E rm).map (eval p)
  let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
  let S := SixOneThirdRemoved.removed (fun _ : G => Set.range rm) z g
  let layout : T ⊕ R ≃ C := (Equiv.sumComm _ _).trans E.symm
  let Q := ((F⁻¹ : Matrix C C ℂ).submatrix (fun i : T => layout (Sum.inl i)) id).mulVecLin
  have hF : F.det ≠ 0 := by
    change ((sourceSharedThirdFrame (B:=B) g E rm).map (eval p)).det ≠ 0
    rwa [← RingHom.mapMatrix_apply,← RingHom.map_det]
  obtain ⟨Y,hY⟩ := physicalKernelBasis_from_matrix_layout F hF layout
  have hY' (j : R) : (Y j).val = z (rm j) := by
    rw [hY]
    funext c
    change (sourceSharedThirdFrame (B:=B) g E rm).map (eval p) c (E.symm (Sum.inl j)) = _
    simp [sourceSharedThirdFrame,z]
  have hspan : S = LinearMap.ker Q := by
    have hr : z '' Set.range rm = (LinearMap.ker Q).subtype '' Set.range Y := by
      ext x
      constructor
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩
        exact ⟨Y j,⟨j,rfl⟩,hY' j⟩
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩
        exact ⟨rm j,⟨j,rfl⟩,(hY' j).symm⟩
    change Submodule.span ℂ (z '' Set.range rm) = _
    rw [hr,← Submodule.map_span,Y.span_eq,Submodule.map_top,Submodule.range_subtype]
  have hQ : Surjective Q := by
    intro y
    let x (c : C) := (E c).elim (fun _ => 0) y
    refine ⟨F.mulVec x,?_⟩
    funext t
    change F⁻¹.mulVec (F.mulVec x) (E.symm (Sum.inr t)) = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hF.isUnit,Matrix.one_mulVec]
    simp [x]
  let e := Q.quotKerEquivOfSurjective hQ
  refine ⟨(Submodule.quotEquivOfEq _ _ hspan).trans e,?_⟩
  intro v t
  change e ((LinearMap.ker Q).mkQ v) t = Q v t
  simpa only [e,Submodule.mkQ_apply] using
    congrFun (Q.quotKerEquivOfSurjective_apply_mk hQ v) t
end
end RectangularH3.FirstAxes.SixOne
