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
  have hh : ∀ j : Fin 25, ownerNext2320 (ownerPrev2320 j) = j := by decide +kernel
  exact hh g

theorem next_y_union_spans2320 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t) (i : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t (ownerNext2320 i)) (yBank2320 t i))) = ⊤ := by
  let g := ownerNext2320 i
  have hK := (cyclic_dimensions g).2.1
  have hM := (cyclic_dimensions i).1
  have hle : K g.val ≤ M i.val := by omega
  let s : YChoice2320 i :=
    ⟨Fin.castLE hle, fun _ _ h => Fin.ext (congrArg (fun k : Fin (M i.val) => k.val) h)⟩
  let B := fun j : Fin (M g.val) ⊕ Fin (K g.val) => fun l => t (rawYIndex2320 (yLabels2320 i s j) l)
  have hLI : LinearIndependent ℂ B := h.1 i s
  have hcard : Fintype.card (Fin (M g.val) ⊕ Fin (K g.val)) =
      Module.finrank ℂ (Fin 47 → ℂ) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Module.finrank_fin_fun]
    exact yBankSize2320 i
  have hb := hLI.span_eq_top_of_card_eq_finrank' hcard
  rw [eq_top_iff, ← hb]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  rcases j with j|j
  · exact ⟨.inl j,rfl⟩
  · exact ⟨.inr (s j),rfl⟩

theorem own_prev_y_union_spans2320 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t) (g : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t g) (yBank2320 t (ownerPrev2320 g)))) = ⊤ := by
  simpa only [next_prev2320] using next_y_union_spans2320 t h (ownerPrev2320 g)

#print axioms own_prev_y_union_spans2320
end RectangularH3.G29OneTarget
