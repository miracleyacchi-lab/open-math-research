import SixOneActualRemovedLabels
import SixOneActualReceiverBudget
namespace RectangularH3.FirstAxes.SixOne
open Function

abbrev ActualD1Free (k s : ℕ) {P : Type*} (g : Fin 6)
    (packet : P ↪ ActualD1Label k s) :=
  {l : ActualD1Label k s // l ∉ Set.range (actualD1RemovedEmbed k s g) ∧ l ∉ Set.range packet}

abbrev ActualD1OtherDonor (g donor : Fin 6) :=
  {u : Fin 6 // u ≠ donor ∧ u ≠ g ∧ u+1 ≠ g ∧ u+2 ≠ g}

def actualD1OtherDonorFree (k s : ℕ) {P : Type*} (g donor : Fin 6)
    (packet : P ↪ ActualD1Label k s) (hp : ∀ j, (packet j).1 = donor)
    (u : ActualD1OtherDonor g donor) :
    Fin (d1ActualM k s u.val) ↪ ActualD1Free k s g packet where
  toFun j := ⟨⟨u.val,j⟩, by
    constructor
    · rw [actualD1Removed_range]
      exact fun h => h.elim u.property.2.1 (fun q =>
        q.elim u.property.2.2.1 u.property.2.2.2)
    · rintro ⟨p,h⟩
      exact u.property.1 ((congrArg Sigma.fst h).symm.trans (hp p))⟩
  inj' := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2

theorem actualD1OtherDonorFree_capacity {k s : ℕ} (hk : 9 ≤ k) (g donor : Fin 6)
    (u : ActualD1OtherDonor g donor) :
    Fintype.card (Fin (d1ActualK k s g)) ≤
      Fintype.card (Fin (d1ActualM k s u.val)) := by
  simpa only [Fintype.card_fin] using d1ActualExterior_capacity hk u.val g

end RectangularH3.FirstAxes.SixOne
