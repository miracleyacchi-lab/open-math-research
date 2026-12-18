import ElevenScalarPersistence

namespace RectangularH3.ElevenCore

noncomputable def scalarFactors (z : Fin 13 → ℂ) (j : Unit ⊕ SwapIndex) :
    (Fin 9 → ℂ) × (Fin 6 → ℂ) :=
  match j with
  | .inl _ => (fun i => (rootFactor leftNodes z).coeff i.val,
               fun i => (rootFactor rightNodes z).coeff i.val)
  | .inr p => (fun i => (swapLeft z leftNodes p.1.val p.2.val).coeff i.val,
               fun i => (swapRight z rightNodes p.1.val p.2.val).coeff i.val)

theorem scalarFactors_product (z : Fin 13 → ℂ) (j : Unit ⊕ SwapIndex) :
    scalarProduct (scalarFactors z j).1 (scalarFactors z j).2 =
      scalarBasisFamily z j := by
  cases j <;> rfl

theorem scalarFactors_transverse (z : Fin 13 → ℂ)
    (hz : Function.Injective z) (j : Unit ⊕ SwapIndex) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z
        (scalarProduct d.1 (scalarFactors z j).2 +
         scalarProduct (scalarFactors z j).1 d.2)) := by
  cases j with
  | inl u => exact original_scalar_transverse z hz
  | inr p => exact swapped_scalar_transverse z hz p.1 p.2

theorem scalar_nonmarked_joint_surjective
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (pick : Fin 35 → Unit ⊕ SwapIndex) :
    Function.Surjective (fun d : Fin 35 → (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      fun j => scalarEvaluation z
        (scalarProduct (d j).1 (scalarFactors z (pick j)).2 +
         scalarProduct (scalarFactors z (pick j)).1 (d j).2)) := by
  classical
  intro c
  choose d hd using fun j : Fin 35 =>
    scalarFactors_transverse z hz (pick j) (c j)
  exact ⟨d,funext hd⟩

#print axioms scalar_nonmarked_joint_surjective
end RectangularH3.ElevenCore
