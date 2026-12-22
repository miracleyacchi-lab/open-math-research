import X2OriginalMaximalBasicHall1444
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace RectangularH3.X2
open RectangularH3.X1 Module Submodule
variable {K I J L : Type*} [Field K] [Fintype I] [Fintype J]

/-- The missing independent directions can be chosen as literal pure
coordinate products. Each product uses one of the original unused
routine labels. This is an exact quotient dimension count, with no
requirement that the number of basic labels exhaust the quotient. -/
theorem exact_pure_residual_carry1521
    (H : Submodule K (I×J→K)) (free : Finset L)
    (hfree : finrank K ((I×J→K) ⧸ H) ≤ free.card) :
    ∃ s : Finset L, s⊆free ∧ s.card=finrank K ((I×J→K) ⧸ H) ∧
      ∃ y : s→I→K, ∃ z : s→J→K,
        LinearIndependent K (fun l : s => H.mkQ (freeThirdColumn0134 (y l) (z l))) ∧
        H ⊔ Submodule.span K (Set.range (fun l : s => freeThirdColumn0134 (y l) (z l))) = ⊤ := by
  classical
  let b := Pi.basisFun K (I×J)
  let c : I×J → ((I×J→K) ⧸ H) := H.mkQ ∘ b
  obtain ⟨S,_,_,hSpan,hLI⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K c) (Set.empty_subset (Set.univ : Set (I×J)))
  have hFin : S.Finite := Set.toFinite S
  let _ : Fintype S := hFin.fintype
  have he : Set.range (fun p : S => c p.val) = c '' S := by
    ext x
    simp [Set.mem_range,Set.mem_image]
  have hTop : Submodule.span K (Set.range (fun p : S => c p.val)) = ⊤ := by
    rw [he]
    apply top_unique
    have hC : Submodule.span K (Set.range c) = ⊤ := by
      change Submodule.span K (Set.range (H.mkQ ∘ b)) = ⊤
      rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr H.mkQ_surjective
    rw [←hC,←Set.image_univ]
    exact Submodule.span_le.mpr hSpan
  have hz := finrank_span_eq_card (show LinearIndependent K (fun p : S => c p.val) from hLI)
  rw [hTop,finrank_top] at hz
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hfree
  let e : s ≃ S := Fintype.equivOfCardEq ((Fintype.card_coe s).trans (hc.trans hz))
  let y (l : s) := Pi.basisFun K I (e l).val.1
  let z (l : s) := Pi.basisFun K J (e l).val.2
  have hp (l : s) : freeThirdColumn0134 (y l) (z l) = b (e l).val := by
    funext p
    rcases p with ⟨u,v⟩
    simp only [freeThirdColumn_apply0134,y,z,b,Pi.basisFun_apply,Pi.single_apply]
    rcases (e l).val with ⟨u',v'⟩
    by_cases hu : u=u' <;> by_cases hv : v=v' <;> simp [hu,hv]
  have hEq : (fun l : s => H.mkQ (freeThirdColumn0134 (y l) (z l))) =
      (fun p : S => c p.val) ∘ e := by
    funext l
    rw [hp]
    rfl
  refine ⟨s,hs,hc,y,z,?_,?_⟩
  · rw [hEq]
    exact (show LinearIndependent K (fun p : S => c p.val) from hLI).comp e e.injective
  · apply (Submodule.map_mkQ_eq_top H _).mp
    rw [Submodule.map_span,←Set.range_comp]
    change Submodule.span K (Set.range (fun l : s => H.mkQ (freeThirdColumn0134 (y l) (z l))))=⊤
    rw [hEq,Set.range_comp]
    simpa only [e.surjective.range_eq,Set.image_univ] using hTop

#print axioms exact_pure_residual_carry1521
end RectangularH3.X2
