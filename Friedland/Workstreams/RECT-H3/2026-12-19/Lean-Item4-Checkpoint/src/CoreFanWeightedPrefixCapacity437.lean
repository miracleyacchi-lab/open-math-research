import CoreFanWeightedPrefixRank435
import Mathlib.Data.Fin.Embedding

namespace RectangularH3.FortyEight.SmallWide

theorem fan_weighted_prefix_capacity437 {a r : ℕ} (U : Finset (Fin r))
    (h : a+U.card≤r) :
    Nonempty (Fin a ↪ {i : Fin r // i ∉ Set.range
      (Function.Embedding.subtype (fun i => i ∈ U))}) := by
  classical
  let E := {i : Fin r // i ∉ Set.range (Function.Embedding.subtype (fun i => i ∈ U))}
  have hc : Fintype.card E = r-U.card := by
    have he : E ≃ {i : Fin r // i ∉ U} :=
      { toFun := fun i => ⟨i.val,fun hi => i.property ⟨⟨i.val,hi⟩,rfl⟩⟩
        invFun := fun i => ⟨i.val,fun ⟨j,hj⟩ => i.property (hj ▸ j.property)⟩
        left_inv := by intro i; rfl
        right_inv := by intro i; rfl }
    rw [Fintype.card_congr he,Fintype.card_subtype_compl (fun i : Fin r => i∈U),
      Fintype.card_coe,Fintype.card_fin]
  exact ⟨(Fin.castLEEmb (show a≤Fintype.card E by rw [hc]; omega)).trans
    (Fintype.equivFin E).symm.toEmbedding⟩

#print axioms fan_weighted_prefix_capacity437
end RectangularH3.FortyEight.SmallWide
