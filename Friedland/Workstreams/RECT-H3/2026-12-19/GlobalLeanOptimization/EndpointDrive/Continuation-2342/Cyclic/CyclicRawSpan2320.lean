import CyclicNativeRawGuard2320
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators

def yBank2320 (t : RawYZ2320 → ℂ) (g : Fin 25) (j : Fin (M g.val)) (l : Fin 47) : ℂ :=
  t (rawYIndex2320 (nativeLabel g j) l)

def zBank2320 (t : RawYZ2320 → ℂ) (g : Fin 25) (j : Fin (M g.val)) (k : Fin 75) : ℂ :=
  t (rawZIndex2320 (nativeLabel g j) k)

def yRemoved2320 (t : RawYZ2320 → ℂ) (g : Fin 25) :=
  Submodule.span ℂ (Set.range (yBank2320 t g))

def zRemoved2320 (t : RawYZ2320 → ℂ) (g : Fin 25) :=
  Submodule.span ℂ (Set.range (Sum.elim (zBank2320 t g) (zBank2320 t (ownerPrev2320 g))))

theorem next_prev2320 (g : Fin 25) : ownerNext2320 (ownerPrev2320 g) = g := by
  apply Fin.ext
  change ((g.val + 24) % 25 + 1) % 25 = g.val
  have hg := g.isLt
  omega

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
  have hK := (cyclic_dimensions (ownerNext2320 i)).2.1
  have hM := (cyclic_dimensions i).1
  have hle : K (ownerNext2320 i).val ≤ M i.val := by
    rcases hK with he|he <;> rcases hM with he'|he' <;> rw [he, he'] <;> decide
  let s : YChoice2320 i :=
    ⟨Fin.castLE hle, fun _ _ h => Fin.ext (congrArg (fun k : Fin (M i.val) => k.val) h)⟩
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
