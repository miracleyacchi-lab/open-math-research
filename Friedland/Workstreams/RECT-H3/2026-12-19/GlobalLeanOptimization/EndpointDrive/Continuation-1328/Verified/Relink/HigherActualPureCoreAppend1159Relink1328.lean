import HigherActualT0JoinedKernelRelink1300
import HigherActualOneBlockProducts
import HigherActualEdgeEigenbasis
import Case3aComplexFtaMinimum0925

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Literal row append in the HIGHER §3 private-core construction.
The previous owner labels stay in `Sum.inl`; the new row is
`Sum.inr ()`. A simple actual difference yields a genuinely pure
basis increment in those labels and retains all previous pure products. -/
theorem higher_actual_pure_core_append1159
    {I H Y W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (s l : I) (A : Module.End ℂ Y)
    (simple : A.charpoly.Separable)
    (core : Basis H ℂ (LinearMap.ker (higherRowSum F)))
    (pure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    let G : I ⊕ Unit → Y →ₗ[ℂ] W := Sum.elim F (fun _ => F s + (F l).comp A)
    ∃ B : Basis (H ⊕ Fin (finrank ℂ Y)) ℂ (LinearMap.ker (higherRowSum G)),
      (∀ j, (B (.inl j)).val = Sum.elim (core j).val (fun _ => 0)) ∧
      (∀ j, ∃ (x : I ⊕ Unit → ℂ) (y : Y), (B j).val = thirdPureRow x y) := by
  classical
  let _ : IsAlgClosed ℂ := RectangularH3.Backwards107.case3a_complex_alg_closed_minimum_0925
  obtain ⟨v,eig,_,heig⟩ :=
    higher_edge_actual_eigenbasis A (IsAlgClosed.splits A.charpoly) simple
  let G : I ⊕ Unit → Y →ₗ[ℂ] W := Sum.elim F (fun _ => F s + (F l).comp A)
  let Q := higherRowSum F
  let old : Y →ₗ[ℂ] (I → Y) := LinearMap.single ℂ (fun _ : I => Y) s
  let blk : Y →ₗ[ℂ] (I → Y) := LinearMap.single ℂ (fun _ : I => Y) l
  let L := Q.comp (LinearMap.fst ℂ (I → Y) Y +
    (old + blk.comp A).comp (LinearMap.snd ℂ (I → Y) Y))
  let split : ((I → Y) × Y) ≃ₗ[ℂ] ((I ⊕ Unit) → Y) :=
    { toFun := fun x => Sum.elim x.1 (fun _ => x.2)
      invFun := fun w => (w ∘ Sum.inl, w (.inr ()))
      left_inv := fun _ => rfl
      right_inv := by
        intro w; funext i; rcases i with i|⟨⟩ <;> rfl
      map_add' := by
        intro _ _; funext i; cases i <;> rfl
      map_smul' := by
        intro _ _; funext i; cases i <;> rfl }
  have hsingle (i : I) (y : Y) : Q (Pi.single i y) = F i y := by
    simp [Q,higherRowSum,LinearMap.sum_apply,Pi.single_apply,apply_ite]
  have hG (p : (I → Y) × Y) : higherRowSum G (split p) = L p := by
    change higherRowSum G (Sum.elim p.1 (fun _ => p.2)) =
      Q (p.1 + (Pi.single s p.2 + Pi.single l (A p.2)))
    rw [map_add,map_add,hsingle,hsingle]
    simp only [G,Q,higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      LinearMap.add_apply,Fintype.sum_unique]
  have hker : (LinearMap.ker L).map split.toLinearMap =
      LinearMap.ker (higherRowSum G) := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact LinearMap.mem_ker.mpr ((hG p).trans (LinearMap.mem_ker.mp hp))
    · intro h
      refine ⟨split.symm z,LinearMap.mem_ker.mpr ?_,split.apply_symm_apply z⟩
      rw [← hG,split.apply_symm_apply]
      exact LinearMap.mem_ker.mp h
  let E := (split.submoduleMap (LinearMap.ker L)).trans (LinearEquiv.ofEq _ _ hker)
  have hE (p : LinearMap.ker L) : (E p).val = split p.val := rfl
  obtain ⟨B,ho,hn⟩ := higher_one_block_product_basis Q old blk A core v eig heig
  refine ⟨B.map E,?_ ,?_⟩
  · intro j
    rw [Basis.map_apply,hE,ho]
    rfl
  · intro j
    rw [Basis.map_apply,hE]
    rcases j with j|j
    · obtain ⟨x,y,hy⟩ := pure j
      refine ⟨Sum.elim x (fun _ => 0),y,?_⟩
      rw [ho,hy]
      funext k
      rcases k with k|⟨⟩
      · rfl
      · exact (zero_smul ℂ y).symm
    · refine ⟨Sum.elim (fun i => -(if i = s then 1 else 0) -
          eig j * (if i = l then 1 else 0)) (fun _ => 1),v j,?_⟩
      rw [hn]
      funext k
      rcases k with k|⟨⟩
      · change -((Pi.single s (v j) : I → Y) k) - eig j • (Pi.single l (v j) : I → Y) k = _
        by_cases hs : k = s <;> by_cases hl : k = l <;>
          simp [thirdPureRow,Pi.single_apply,hs,hl,sub_smul]
      · exact (one_smul ℂ (v j)).symm

#print axioms higher_actual_pure_core_append1159
end RectangularH3.LowDeficit
