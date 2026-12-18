import CoreFanProductKernel196
import CoreFanRecordIndependence195
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A common, literal quotient map and genuine kernel products are
sufficient to obtain the record kernel exactly. Neither the dimension
of a collection of abstract columns nor containment by itself suffices. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

variable {K U V Z Q I J H : Type*} [Field K]
  [Fintype U] [Fintype V] [Fintype Z] [Fintype Q]
  [Fintype I] [Fintype J] [Fintype H]

abbrev CoreAmbient197 (K U V Z : Type*) := U × (V ⊕ Z) → K

omit [Fintype V] [Fintype Z] [Fintype Q] in
theorem coreFan_fullMap_onto197
    (L : (U × V → K) →ₗ[K] (Q → K))
    (F : U → (Z → K) →ₗ[K] (Q → K))
    (onto : Function.Surjective (coreBlockMap196 F)) :
    Function.Surjective (fullCoreMap196 L F) := by
  intro y
  obtain ⟨v,hv⟩ := onto y
  let w : CoreAmbient197 K U V Z :=
    fun q => Sum.elim (fun _ => 0) (fun z => v (q.1,z)) q.2
  refine ⟨w,?_⟩
  change L 0 + coreBlockMap196 F v = y
  rw [map_zero,zero_add,hv]

theorem coreFan_exact_kernel197
    (L : (U × V → K) →ₗ[K] (Q → K))
    (F : U → (Z → K) →ₗ[K] (Q → K))
    (onto : Function.Surjective (coreBlockMap196 F))
    (scalar : I → CoreAmbient197 K U V Z)
    (spare : J → CoreAmbient197 K U V Z)
    (core : H → CoreAmbient197 K U V Z)
    (card : Fintype.card I + (Fintype.card J + Fintype.card H) + Fintype.card Q =
      Fintype.card U * (Fintype.card V + Fintype.card Z))
    (hs : ∀ i, scalar i ∈ LinearMap.ker (fullCoreMap196 L F))
    (ht : ∀ j, spare j ∈ LinearMap.ker (fullCoreMap196 L F))
    (hc : ∀ j, core j ∈ LinearMap.ker (fullCoreMap196 L F))
    (ind : LinearIndependent K (Sum.elim scalar (Sum.elim spare core))) :
    Submodule.span K (Set.range (Sum.elim scalar (Sum.elim spare core))) =
      LinearMap.ker (fullCoreMap196 L F) := by
  classical
  let M := fullCoreMap196 L F
  have hr : LinearMap.range M = ⊤ :=
    LinearMap.range_eq_top.mpr (coreFan_fullMap_onto197 L F onto)
  have hdim := M.finrank_range_add_finrank_ker
  rw [hr,finrank_top] at hdim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_sum] at hdim
  change Submodule.span K _ = LinearMap.ker M
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i | j | k,rfl⟩
    · exact hs i
    · exact ht j
    · exact hc k
  · rw [finrank_span_eq_card ind,Fintype.card_sum,Fintype.card_sum]
    omega

#print axioms coreFan_exact_kernel197
end RectangularH3.FortyEight.SmallWide
