import PaperSmallSlotRows64
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
noncomputable def responseCoeffs (s : Moves) : CoreC →ₗ[ℂ] SlotC :=
  ∑ j : Fin 20, (LinearMap.proj (moveLabel j)).smulRight (s j)
theorem responseCoeffs_apply (s : Moves) (c : CoreC) :
    responseCoeffs s c=∑ j : Fin 20, c (moveLabel j) • s j := by
  simp only [responseCoeffs,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
theorem response_seed (s : Moves) (j : Fin 20) :
    responseCoeffs s (chosenCore j)=s j := by
  rw [responseCoeffs_apply]
  calc
    _=chosenCore j (moveLabel j) • s j := by
      apply Finset.sum_eq_single j
      · intro i _ hn
        have h : moveLabel i≠moveLabel j := by
          intro ht
          apply hn
          apply Fin.ext
          have hv := congrArg Fin.val ht
          change 6+i.val=6+j.val at hv
          omega
        simp [chosenCore,h]
      · simp
    _=_ := by simp [chosenCore]
noncomputable def evalPsi (s : Moves) : SpaceC →ₗ[ℂ] SlotC :=
  ((LinearMap.snd ℂ CoreC SlotC)+(responseCoeffs s).comp (LinearMap.fst ℂ CoreC SlotC)).comp
    seedFrame.symm.toLinearMap
theorem evalPsi_apply (s : Moves) (q : SpaceC) :
    evalPsi s q=(seedFrame.symm q).2 + responseCoeffs s (seedFrame.symm q).1 := rfl
theorem eval_seed (s : Moves) (j : Fin 20) :
    evalPsi s (seedPoint j)=s j := by
  rw [evalPsi_apply,seedPoint_coords,response_seed]
  exact zero_add _
noncomputable def jointF (s v : Moves) : Moves :=
  fun j => evalPsi s (movedPoint j (v j))
noncomputable def quadraticTerm (v : Moves) : Moves :=
  fun j => (seedFrame.symm (crossTerm (v j))).2
noncomputable def mixedTerm (s v : Moves) : Moves :=
  fun j => responseCoeffs s (seedFrame.symm (moveDirection j (v j))).1
noncomputable def cubicTerm (s v : Moves) : Moves :=
  fun j => responseCoeffs s (seedFrame.symm (crossTerm (v j))).1
theorem deformation_polynomial (s v : Moves) :
    jointF s v=s+movingPartial v+quadraticTerm v+mixedTerm s v+cubicTerm s v := by
  funext j
  change evalPsi s (movedPoint j (v j)) =
    s j+movingPartial v j+quadraticTerm v j+mixedTerm s v j+cubicTerm s v j
  rw [movedPoint,map_add,map_add,eval_seed,evalPsi_apply,evalPsi_apply,
    movingPartial_apply,scalarPartial_apply]
  unfold quadraticTerm mixedTerm cubicTerm moveDirection moveLabel
  ac_rfl
theorem crossTerm_zero : crossTerm (0 : SlotC)=0 := by
  funext k
  simp [crossTerm,dx,dy]
theorem jointF_zero : jointF 0 0=0 := by
  rw [deformation_polynomial]
  ext j k
  simp [quadraticTerm,mixedTerm,cubicTerm,crossTerm_zero,moveDirection,responseCoeffs]
#print axioms deformation_polynomial
#print axioms jointF_zero
end RectangularH3.Paper.SmallSeam
