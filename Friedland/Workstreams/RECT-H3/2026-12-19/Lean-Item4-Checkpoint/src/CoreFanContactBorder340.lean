import CoreFanActualContactSupport322

/-! Radical membership in the actual polynomial bordered kernel, without
assuming independently moving contact spaces. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

theorem contact_transpose_range340 {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (D : Matrix V U ℂ) (y : U → ℂ)
    (hy : ∀ w : U → ℂ, D *ᵥ w = 0 → y ⬝ᵥ w = 0) :
    ∃ z, D.transpose *ᵥ z = y := by
  have h : dotProductEquiv ℂ U y ∈ range D.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    exact hy w (LinearMap.mem_ker.mp hw)
  obtain ⟨z,hz⟩ := h
  let v := (dotProductEquiv ℂ V).symm z
  refine ⟨v,(dotProductEquiv ℂ U).injective ?_⟩
  apply LinearMap.ext
  intro w
  have hz' := LinearMap.congr_fun hz w
  change z (D *ᵥ w) = y ⬝ᵥ w at hz'
  change (D.transpose *ᵥ v) ⬝ᵥ w = y ⬝ᵥ w
  rw [dotProduct_comm, dotProduct_transpose_mulVec]
  exact ((LinearMap.congr_fun ((dotProductEquiv ℂ V).apply_symm_apply z) (D *ᵥ w))).trans hz'

theorem actual_border_radical_mem340 {a b c r : ℕ}
    (i : Fin r) (x : Arm293 a b c r → ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ)
    (u : PairArm300 a b → ℂ)
    (hD : ((contactTests300 i f).map (eval x)) *ᵥ u = 0)
    (hH : ∀ w : PairArm300 a b → ℂ,
      ((contactTests300 i f).map (eval x)) *ᵥ w = 0 →
      (((hessianPoly300 i f).map (eval x)) *ᵥ u) ⬝ᵥ w = 0) :
    ((pairPoly300 (c:=c) i).map (eval x)) *ᵥ u ∈ actualContactSum302 f x := by
  obtain ⟨z,hz⟩ := contact_transpose_range340 _ _ hH
  unfold actualContactSum302
  apply Submodule.mem_sup_left
  apply (le_iSup (fun j : Fin r => (ker ((literalBorder300 j f).map (eval x)).mulVecLin).map
    ((contactImagePoly300 j).map (eval x)).mulVecLin) i)
  refine ⟨Sum.elim u z, LinearMap.mem_ker.mpr ?_, ?_⟩
  · change (literalBorder300 i f).map (eval x) *ᵥ Sum.elim u z = 0
    rw [literal_border_eval300,Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl j => simpa [Function.comp_def] using congrFun hD j
    | inr j =>
      simp [Function.comp_def,Matrix.neg_mulVec,← hz]
  · funext j
    change ((contactImagePoly300 i).map (eval x) *ᵥ Sum.elim u z) j = _
    rw [contact_image_eval300,pair_tangent_eval300]
    rfl

#print axioms actual_border_radical_mem340
end
end RectangularH3.FortyEight.SmallWide
