import CyclicRawHeadData2342
import CyclicNativeCofactors2320
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators

theorem span_union_of_selected_basis2342 {F U I J D : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Fintype I] [Fintype D]
    (v : I → U) (w : J → U) (s : D → J)
    (h : LinearIndependent F (Sum.elim v (w ∘ s)))
    (hc : Fintype.card (I ⊕ D) = Module.finrank F U) :
    Submodule.span F (Set.range (Sum.elim v w)) = ⊤ := by
  rw [eq_top_iff, ← h.span_eq_top_of_card_eq_finrank' hc]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  rcases j with j|j
  · exact ⟨.inl j,rfl⟩
  · exact ⟨.inr (s j),rfl⟩

set_option maxHeartbeats 200000 in
theorem next_y_union_spans2320 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t) (i : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t (ownerNext2320 i)) (yBank2320 t i))) = ⊤ := by
  let s := firstOwn2320 i
  have hc : Fintype.card (Fin (M (ownerNext2320 i).val) ⊕ Fin (K (ownerNext2320 i).val)) =
      Module.finrank ℂ (Fin 47 → ℂ) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Module.finrank_fin_fun]
    exact yBankSize2320 i
  have he : Sum.elim (yBank2320 t (ownerNext2320 i)) (yBank2320 t i ∘ s) =
     (fun j => fun l => t (rawYIndex2320 (yLabels2320 i s j) l)) := by
    funext j
    rcases j with j|j <;> rfl
  apply span_union_of_selected_basis2342 _ _ s _ hc
  rw [he]
  exact h.1 i s

theorem own_prev_y_union_spans2320 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t) (g : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t g) (yBank2320 t (ownerPrev2320 g)))) = ⊤ := by
  simpa only [next_prev2320] using next_y_union_spans2320 t h (ownerPrev2320 g)

#print axioms own_prev_y_union_spans2320
end RectangularH3.G29OneTarget
