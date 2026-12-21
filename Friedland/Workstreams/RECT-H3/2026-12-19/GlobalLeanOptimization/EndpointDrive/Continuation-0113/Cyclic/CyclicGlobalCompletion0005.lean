import CyclicCompletedRow0005
import CyclicCompletionPhysical0005
import CyclicNativeFullProjection0005
import CyclicActualConsumer2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix LinearMap
open scoped BigOperators TensorProduct

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

theorem cyclic_fill_col_in_kernel0005 (t : RawYZ2320 → ℂ) (g : Fin 25) (j : CyclicHeadRowLabel0005 g) :
    embedPhysicalRow2320 g (fun q => cyclicFill0005 (yBank2320 t g)
      (Sum.elim (zBank2320 t g) (zBank2320 t (ownerPrev2320 g))) q j) ∈ (g29NativeQuotient2320 t).ker := by
  classical
  rcases j with ⟨i,k⟩ | ⟨l,j⟩
  · have he : embedPhysicalRow2320 g (fun q => cyclicFill0005 (yBank2320 t g)
        (Sum.elim (zBank2320 t g) (zBank2320 t (ownerPrev2320 g))) q (.inl (i,k))) =
      pureCyclic2258 (rowDirection2320 g) (yBank2320 t g i) (Pi.single k 1) := by
      funext q
      by_cases h : q.1 = g <;>
        by_cases h' : q.2.2 = k <;>
        simp [embedPhysicalRow2320, cyclicFill0005, pureCyclic2258, rowDirection2320, h,h']
    rw [he]
    exact native_proj_head_y_zero0005 t g _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · let z := Sum.elim (zBank2320 t g) (zBank2320 t (ownerPrev2320 g))
    have he : embedPhysicalRow2320 g (fun q => cyclicFill0005 (yBank2320 t g)
        z q (.inr (l,j))) = pureCyclic2258 (rowDirection2320 g) (Pi.single l 1) (z j) := by
      funext q
      by_cases h : q.1 = g <;>
        by_cases h' : q.2.1 = l <;>
        simp [embedPhysicalRow2320, cyclicFill0005, pureCyclic2258, rowDirection2320, h,h']
    rw [he]
    exact native_proj_head_z_zero0005 t g _ _ (Submodule.subset_span ⟨j,rfl⟩)

theorem image_mulvec_mem0005 {I J Z : Type*} [Fintype J] [AddCommGroup Z] [Module ℂ Z]
    (B : Matrix I J ℂ) (e : (I → ℂ) →ₗ[ℂ] Z) (S : Submodule ℂ Z)
    (H : ∀ j, e (fun p => B p j) ∈ S) (x : J → ℂ) : e (B.mulVec x) ∈ S := by
  have hr : B.mulVecLin.range ≤ S.comap e := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact H j
  exact hr ⟨x,rfl⟩

theorem native_M_range_of_completed_rows0113 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (hc : ∀ i, Function.Injective (center i))
    (h : ∀ g, Function.Surjective ((cyclicCompletedRow0005 A center speed dest g).map (eval t)).mulVec) :
    ∀ u, u ∈ cyclicSeedRange2342 A center speed (cyclicDestVector0005 dest) t := by
  let S := cyclicSeedRange2342 A center speed (cyclicDestVector0005 dest) t
  have hHead : (g29NativeQuotient2320 t).ker ≤ S := by
    apply physical_seed_head_closes2320 t ht
    · exact cyclic_seed_y2342 A center speed _ t
    · exact cyclic_seed_own2342 A center speed _ t
    · intro g j u
      have hh := cyclic_seed_prev_next2342 A center speed (cyclicDestVector0005 dest)
        t hc (ownerPrev2320 g) j u
      rw [next_prev2320] at hh
      exact hh
  have hRow (g : Fin 25) (z : Fin 47 × Fin 75 → ℂ) : embedPhysicalRow2320 g z ∈ S := by
    obtain ⟨w,hw⟩ := h g z
    rw [← hw]
    apply image_mulvec_mem0005
    intro j
    rw [eval_cyclic_completed_row0005]
    rcases j with j|j
    · exact hHead (cyclic_fill_col_in_kernel0005 t g j)
    · exact cyclic_completion_col_mem0005 A center speed dest g t j
  intro u
  change u ∈ S
  rw [← sum_physical_rows2320 u]
  exact S.sum_mem (fun g _ => hRow g (physicalRow2320 g u))

theorem grid_from_local_completed_rows0005
    (hc : ∀ i, Function.Injective (center i)) (hs : ∀ i, Function.Injective (speed i))
    (h : ∀ g, ∃ t : RawYZ2320 → ℂ,
      Function.Surjective ((cyclicCompletedRow0005 A center speed dest g).map (eval t)).mulVec) :
    GridSpan 25 47 75 608 := by
  obtain ⟨t,ht,hg⟩ := cyclic_completed_rows_common0005 A center speed dest h
  let V := cyclicDestVector0005 dest
  let B := (cyclicCommonMatrix2342 A center speed V).map (eval (physicalSeed2342 t))
  let Q := g29NativeQuotient2320 t
  have hM : ∀ x, x ∈ B.mulVecLin.range :=
    native_M_range_of_completed_rows0113 A center speed dest t ht hc hg
  have hQ : Function.Surjective Q := native_quotient_onto0005 t
  have hTail : Function.Surjective (Q.comp B.mulVecLin) := by
    intro y
    obtain ⟨x,hx⟩ := hQ y
    obtain ⟨w,hw⟩ := hM x
    refine ⟨w,?_⟩
    change Q (B.mulVecLin w) = y
    rw [hw]
    exact hx
  exact cyclic_actual_grid_of_projected2342 A center speed V hc hs t ht hTail

#print axioms grid_from_local_completed_rows0005
end RectangularH3.G29OneTarget
