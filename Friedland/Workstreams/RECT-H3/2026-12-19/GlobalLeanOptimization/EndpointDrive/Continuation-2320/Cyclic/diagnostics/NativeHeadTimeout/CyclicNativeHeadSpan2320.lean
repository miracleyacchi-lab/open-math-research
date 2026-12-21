import CyclicHeadAssembly2320
import CyclicNativeRawGuard2320
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators TensorProduct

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

/-- Exact quotient of the true own Y and current-plus-predecessor Z
spans, without choosing either quotient's chart. -/
noncomputable def g29NativeQuotient2320 (t : RawYZ2320 → ℂ) :=
  nativeReceiverProject2320 (fun g => (yRemoved2320 t g).mkQ) (fun g => (zRemoved2320 t g).mkQ)

theorem physical_seed_head_closes2320 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (S : Submodule ℂ (TensorIndex 25 47 75 → ℂ))
    (hY : ∀ g j z, pureCyclic2258 (rowDirection2320 g) (yBank2320 t g j) z ∈ S)
    (hOwn : ∀ g y j, pureCyclic2258 (rowDirection2320 g) y (zBank2320 t g j) ∈ S)
    (hPrev : ∀ g j u, pureCyclic2258 (rowDirection2320 g)
      (yBank2320 t (ownerPrev2320 g) j) (zBank2320 t (ownerPrev2320 g) u) ∈ S) :
    (g29NativeQuotient2320 t).ker ≤ S := by
  apply native_head_contains_all_receiver_kernel2320
    (fun g => (yRemoved2320 t g).mkQ) (fun g => (zRemoved2320 t g).mkQ)
    (fun g => (yRemoved2320 t g).mkQ_surjective) (fun g => (zRemoved2320 t g).mkQ_surjective)
  · intro g y hy z
    have hL : yRemoved2320 t g ≤ S.comap
        ((embedTensorRow2320 g).comp ((TensorProduct.mk ℂ _ _).flip z)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change embedTensorRow2320 g (yBank2320 t g j ⊗ₜ[ℂ] z) ∈ S
      rw [embed_tensor_row_pure2320]
      exact hY g j z
    rw [Submodule.ker_mkQ] at hy
    have hh := hL hy
    change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S at hh
    rwa [embed_tensor_row_pure2320] at hh
  · intro g z hz y
    have hStep (u : Fin (M (ownerPrev2320 g).val)) :
        pureCyclic2258 (rowDirection2320 g) y (zBank2320 t (ownerPrev2320 g) u) ∈ S := by
      have hh := predecessor_strip_complete2320 (yBank2320 t g) (yBank2320 t (ownerPrev2320 g))
        (zBank2320 t (ownerPrev2320 g) u) (own_prev_y_union_spans2320 t ht g)
        (S.comap (embedTensorRow2320 g))
        (fun j => by
          change embedTensorRow2320 g (yBank2320 t g j ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) u) ∈ S
          rw [embed_tensor_row_pure2320]
          exact hY _ _ _)
        (fun j => by
          change embedTensorRow2320 g (yBank2320 t (ownerPrev2320 g) j ⊗ₜ[ℂ]
            zBank2320 t (ownerPrev2320 g) u) ∈ S
          rw [embed_tensor_row_pure2320]
          exact hPrev _ _ _) y
      change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) u) ∈ S at hh
      rwa [embed_tensor_row_pure2320] at hh
    have hL : zRemoved2320 t g ≤ S.comap ((embedTensorRow2320 g).comp (TensorProduct.mk ℂ _ _ y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rcases j with j|j
      · change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t g j) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hOwn _ _ _
      · change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) j) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hStep j
    rw [Submodule.ker_mkQ] at hz
    have hh := hL hz
    change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S at hh
    rwa [embed_tensor_row_pure2320] at hh

#print axioms own_prev_y_union_spans2320
#print axioms physical_seed_head_closes2320
end RectangularH3.G29OneTarget
