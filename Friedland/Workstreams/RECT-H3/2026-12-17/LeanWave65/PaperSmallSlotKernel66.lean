import PaperSmallSlotGuard65
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam

theorem pairFrame_sum (M : Matrix JS JS ℂ) (h : M.det≠0) (u : CoreC) (w : SlotC) :
    pairFrame M h (u,w)=(∑ i : Fin 26, u i • M.row (Sum.inl i))+
      ∑ i : Fin 10, w i • M.row (Sum.inr i) := by
  funext k
  rw [pairFrame_apply]
  change (∑ j : JS, Sum.elim u w j * M j k)=_
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.row]

noncomputable def liveFrame (v : Moves) (h : (liveBasis v).det≠0) :
    (CoreC × SlotC) ≃ₗ[ℂ] SpaceC := pairFrame (liveBasis v) h

private theorem live_core_killed (s v : Moves)
    (hm : ∀ i, evalPsi s (markedPoint i)=0) (hv : ∀ j, evalPsi s (movedPoint j (v j))=0)
    (i : Fin 26) : evalPsi s ((liveBasis v).row (Sum.inl i))=0 := by
  refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
  · intro a
    have he : (liveBasis v).row (Sum.inl (Fin.castAdd 20 a))=markedPoint a := by
      rw [markedRow]
      funext k
      simp [liveBasis,Matrix.row]
    rw [he]
    exact hm a
  · intro j
    have he : (liveBasis v).row (Sum.inl (Fin.natAdd 6 j))=movedPoint j (v j) := by
      funext k
      simp only [Matrix.row,liveBasis,Fin.addCases_right]
    rw [he]
    exact hv j

private theorem live_complement_eval (s v : Moves) (i : Fin 10) :
    evalPsi s ((liveBasis v).row (Sum.inr i))=Pi.single i 1 := by
  have h : seedFrame (0,Pi.single i 1) = (liveBasis v).row (Sum.inr i) := by
    rw [seedFrame,pairFrame_apply]
    have he : Sum.elim (0 : CoreC) (Pi.single i (1 : ℂ))=Pi.single (Sum.inr i) 1 := by
      funext j
      rcases j with j|j <;> simp [Pi.single_apply]
    rw [he,Matrix.single_one_vecMul]
    rfl
  rw [←h,evalPsi_apply,LinearEquiv.symm_apply_apply,map_zero,add_zero]

theorem eval_liveFrame (s v : Moves) (h : (liveBasis v).det≠0)
    (hm : ∀ i, evalPsi s (markedPoint i)=0) (hv : ∀ j, evalPsi s (movedPoint j (v j))=0)
    (u : CoreC) (w : SlotC) : evalPsi s (liveFrame v h (u,w))=w := by
  rw [liveFrame,pairFrame_sum,map_add,map_sum,map_sum]
  simp only [map_smul,live_core_killed s v hm hv,smul_zero,Finset.sum_const_zero,zero_add,
    live_complement_eval]
  calc
    _=∑ i : Fin 10, Pi.single i (w i) := by
      apply Finset.sum_congr rfl
      intro i _
      funext j
      by_cases he : j=i <;> simp [he]
    _=w := LinearMap.sum_single_apply (fun _ : Fin 10 => ℂ) w

theorem liveCore_independent (v : Moves) (h : (liveBasis v).det≠0) :
    LinearIndependent ℂ (fun i : Fin 26 => (liveBasis v).row (Sum.inl i)) :=
  ((Matrix.linearIndependent_rows_iff_isUnit).2
    ((Matrix.isUnit_iff_isUnit_det (liveBasis v)).2 (isUnit_iff_ne_zero.mpr h))).comp
    Sum.inl Sum.inl_injective

theorem liveCore_spans_kernel (s v : Moves) (h : (liveBasis v).det≠0)
    (hm : ∀ i, evalPsi s (markedPoint i)=0) (hv : ∀ j, evalPsi s (movedPoint j (v j))=0) :
    LinearMap.ker (evalPsi s) =
      Submodule.span ℂ (Set.range (fun i : Fin 26 => (liveBasis v).row (Sum.inl i))) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨⟨u,w⟩,rfl⟩ := (liveFrame v h).surjective q
    change evalPsi s (liveFrame v h (u,w))=0 at hq
    have hw := (eval_liveFrame s v h hm hv u w).symm.trans hq
    rw [hw,liveFrame,pairFrame_sum]
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact live_core_killed s v hm hv i

#print axioms eval_liveFrame
#print axioms liveCore_independent
#print axioms liveCore_spans_kernel
end RectangularH3.Paper.SmallSeam
