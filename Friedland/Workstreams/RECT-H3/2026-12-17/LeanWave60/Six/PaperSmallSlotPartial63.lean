import PaperSmallSlotAssemble62
import PaperSlotQuotient63
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
abbrev CoreC := Fin 26 → ℂ
abbrev SlotC := Fin 10 → ℂ
abbrev SpaceC := JS → ℂ
noncomputable def rowSynthesis (M : Matrix JS JS ℂ) (h : M.det≠0) :
    SpaceC ≃ₗ[ℂ] SpaceC := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.mpr h)
  exact LinearEquiv.ofBijective M.vecMulLinear
    ⟨Matrix.vecMul_injective_iff_isUnit.mpr hu,Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩
noncomputable def pairFrame (M : Matrix JS JS ℂ) (h : M.det≠0) :
    (CoreC × SlotC) ≃ₗ[ℂ] SpaceC :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 26) (Fin 10) ℂ ℂ).symm.trans (rowSynthesis M h)
theorem pairFrame_apply (M : Matrix JS JS ℂ) (h : M.det≠0) (u : CoreC) (v : SlotC) :
    pairFrame M h (u,v)=M.vecMul (Sum.elim u v) := rfl
theorem pairFrame_agree (B A : Matrix JS JS ℂ) (hB : B.det≠0) (hA : A.det≠0)
    (h : ∀ (i : Fin 26) k, B (Sum.inl i) k=A (Sum.inl i) k) (u : CoreC) :
    pairFrame B hB (u,0)=pairFrame A hA (u,0) := by
  funext k
  rw [pairFrame_apply,pairFrame_apply]
  change (∑ j : JS, Sum.elim u (0 : SlotC) j*B j k) =
    ∑ j : JS, Sum.elim u (0 : SlotC) j*A j k
  simp [Fintype.sum_sum_type,h]
noncomputable def seedFrame : (CoreC × SlotC) ≃ₗ[ℂ] SpaceC :=
  pairFrame (rawBasis.map (Int.castRingHom ℂ)) seed_basis_nonzero
noncomputable def directionFrame (z : Fin 26) : (CoreC × SlotC) ≃ₗ[ℂ] SpaceC :=
  pairFrame ((rawTest z).map (Int.castRingHom ℂ)) (seed_transverse_nonzero z)
theorem seed_agreement (z : Fin 26) (u : CoreC) :
    seedFrame (u,0)=directionFrame z (u,0) := by
  apply pairFrame_agree
  intro i k
  have hi : (idx (Sum.inl i)).val<26 := i.isLt
  simp [rawBasis,rawTest,rawTest36,hi]
noncomputable def scalarPartial (z : Fin 26) : SlotC →ₗ[ℂ] SlotC :=
  relativeRight seedFrame (directionFrame z)
theorem scalarPartial_apply (z : Fin 26) (w : SlotC) :
    scalarPartial z w=(seedFrame.symm (directionFrame z (0,w))).2 := rfl
noncomputable def scalarPartialEquiv (z : Fin 26) : SlotC ≃ₗ[ℂ] SlotC :=
  relativeRightEquiv seedFrame (directionFrame z) (seed_agreement z)
noncomputable def movingPartial : (Fin 20 → SlotC) ≃ₗ[ℂ] (Fin 20 → SlotC) :=
  LinearEquiv.piCongrRight (fun j => scalarPartialEquiv (Fin.natAdd 6 j))
theorem movingPartial_apply (u : Fin 20 → SlotC) (j : Fin 20) :
    movingPartial u j=scalarPartial (Fin.natAdd 6 j) (u j) := rfl
#print axioms scalarPartialEquiv
#print axioms movingPartial_apply
end RectangularH3.Paper.SmallSeam
