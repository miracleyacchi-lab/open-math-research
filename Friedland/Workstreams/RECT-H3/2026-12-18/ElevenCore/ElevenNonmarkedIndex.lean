import ElevenScalarJointDerivative

namespace RectangularH3.ElevenCore

def scalarMarkIndex (i : Unit ⊕ Fin 5) : Unit ⊕ SwapIndex :=
  match i with
  | .inl u => .inl u
  | .inr j => .inr
      (⟨markLeft j, by simp [leftNodes, markLeft]; omega⟩,
       ⟨markRight j, by simp [rightNodes, markRight]⟩)

theorem scalarMarkIndex_injective : Function.Injective scalarMarkIndex := by
  decide

def NonmarkedIndex := {j : Unit ⊕ SwapIndex // j ∉ Set.range scalarMarkIndex}

noncomputable instance : Fintype NonmarkedIndex := by
  classical
  unfold NonmarkedIndex
  infer_instance

theorem nonmarked_card : Fintype.card NonmarkedIndex = 35 := by
  classical
  have h := Fintype.card_subtype_compl (Set.range scalarMarkIndex)
  have hm : Fintype.card (Set.range scalarMarkIndex) = 6 := by
    rw [Fintype.card_congr (Equiv.ofInjective scalarMarkIndex scalarMarkIndex_injective).symm]
    decide
  have ht : Fintype.card (Unit ⊕ SwapIndex) = 41 := by decide
  change Fintype.card NonmarkedIndex + Fintype.card (Set.range scalarMarkIndex) =
    Fintype.card (Unit ⊕ SwapIndex) at h
  omega

noncomputable def nonmarkedPick : Fin 35 ↪ Unit ⊕ SwapIndex :=
  ((Fintype.equivFin NonmarkedIndex).trans (finCongr nonmarked_card)).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

theorem nonmarkedPick_avoids_marks (j : Fin 35) :
    nonmarkedPick j ∉ Set.range scalarMarkIndex :=
  (((Fintype.equivFin NonmarkedIndex).trans (finCongr nonmarked_card)).symm j).property

theorem concrete_nonmarked_joint_surjective (z : Fin 13 → ℂ)
    (hz : Function.Injective z) :
    Function.Surjective (fun d : Fin 35 → (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      fun j => scalarEvaluation z
        (scalarProduct (d j).1 (scalarFactors z (nonmarkedPick j)).2 +
         scalarProduct (scalarFactors z (nonmarkedPick j)).1 (d j).2)) :=
  scalar_nonmarked_joint_surjective z hz nonmarkedPick

end RectangularH3.ElevenCore
