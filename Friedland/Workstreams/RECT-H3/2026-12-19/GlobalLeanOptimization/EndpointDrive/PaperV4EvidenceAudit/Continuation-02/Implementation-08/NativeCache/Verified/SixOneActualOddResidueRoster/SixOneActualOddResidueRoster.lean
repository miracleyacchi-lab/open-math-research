import SixOneD1ResidueGroups
import Mathlib.Logic.Equiv.Set
namespace RectangularH3.FirstAxes.SixOne
noncomputable section

theorem actualD1OddResidueRoster {k p ell K : ℕ} (g : Fin ell)
    (hk : 9 ≤ k) (hp : 2 ≤ p) (hpK : p ≤ 2*k+2) (hK : k ≤ K) (hℓ : 6 ≤ ell) :
    ∃ (outside : d1Group p ell g ↪ {j : Fin p // j.val%ell ≠ g.val})
      (labels : d1Group p ell g ⊕
        (d1Group p ell g ⊕ ↑(Set.range outside)ᶜ) ≃ Fin p)
      (_axes : (d1Group p ell g ⊕ d1Group p ell g) ↪ Fin K),
      (∀ j, labels (Sum.inl j) = j.val) ∧
      (∀ j, labels (Sum.inr (Sum.inl j)) = (outside j).val) := by
  classical
  obtain ⟨⟨e⟩,hK⟩ := d1Group_actual_choices g hk hp hpK hK hℓ
  let leaf := (Equiv.sumCongr e.toEquivRange (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))
  let labels := (Equiv.sumCongr (Equiv.refl _) leaf).trans
    (Equiv.sumCompl (fun j : Fin p => j.val%ell = g.val))
  have hcard : Fintype.card (d1Group p ell g ⊕ d1Group p ell g) ≤ Fintype.card (Fin K) := by
    rw [Fintype.card_sum,Fintype.card_fin,← two_mul]
    exact hK
  obtain ⟨axes⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e,labels,axes,fun _ => rfl,fun _ => rfl⟩
end
end RectangularH3.FirstAxes.SixOne
