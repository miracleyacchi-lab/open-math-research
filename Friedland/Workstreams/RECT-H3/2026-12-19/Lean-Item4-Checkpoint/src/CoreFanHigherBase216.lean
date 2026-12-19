import CoreFanHigherInitial211
import CoreFanHigherIterate213

/-! Initial HIGHER record in the coordinate type used by the path. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

universe u
variable {K I V D : Type u} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup D] [Module K D]

def higherFirstBase216 (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V) :
    (Option I → V) →ₗ[K] ((I → V) × D) :=
  (higherFirstRecord211 F E).comp (higherOptionRows213 (K:=K)).symm.toLinearMap

theorem higherFirstBase_products216 (F : V →ₗ[K] ((I → V) × D))
    (onto : Function.Surjective (higherProjection211 F))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype)) :
    ∃ E : I → V ≃ₗ[K] V, HigherAllProducts213 (higherFirstBase216 F E) := by
  classical
  let b := Module.Free.chooseBasis K (higherProjection211 F).ker
  obtain ⟨E,B,ho,hB⟩ := higherFirstRecord_basis211 F onto inj b
  let e := higherRelabelKer213 (higherFirstRecord211 F E)
  refine ⟨E,ho.comp (higherOptionRows213 (K:=K)).symm.surjective,_,B.map e,?_⟩
  intro j
  refine ⟨fun i => Option.elim i 1 (fun _ => -1),(b j).val,?_⟩
  change ((B.map e) j).val = _
  rw [Basis.map_apply]
  exact hB j

omit [FiniteDimensional K V] in
theorem higherFirstBase_extra216 [DecidableEq I]
    (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V) (v : V) :
    higherFirstBase216 F E (Pi.single (none : Option I) v) = F v := by
  have h : (higherOptionRows213 (K:=K)).symm (Pi.single (none : Option I) v) = ((0 : I → V),v) := by
    apply Prod.ext
    · funext i
      change (Pi.single (none : Option I) v : Option I → V) (.some i) = 0
      simp
    · change (Pi.single (none : Option I) v : Option I → V) none = v
      simp
  change higherFirstRecord211 F E ((higherOptionRows213 (K:=K)).symm (Pi.single none v)) = _
  rw [h,higherFirstRecord_apply211]
  apply Prod.ext
  · funext i
    change E i 0 + (F v).1 i = (F v).1 i
    rw [map_zero,zero_add]
  · rfl

#print axioms higherFirstBase_products216
#print axioms higherFirstBase_extra216
end RectangularH3.FortyEight.SmallWide

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
universe u
variable {K I V D : Type u} [Field K] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]

theorem higherFirstBase_old216
    (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V) (i : I) (v : V) :
    higherFirstBase216 F E (Pi.single (.some i) v) = ((Pi.single i (E i v) : I → V),0) := by
  have h : (higherOptionRows213 (K:=K)).symm (Pi.single (.some i) v) = (Pi.single i v,0) := by
    apply Prod.ext
    · funext j
      change (Pi.single (.some i) v : Option I → V) (.some j) = (Pi.single i v : I → V) j
      by_cases he : j=i <;> simp [he]
    · change (Pi.single (.some i) v : Option I → V) none = 0
      simp
  change higherFirstRecord211 F E ((higherOptionRows213 (K:=K)).symm (Pi.single (.some i) v)) = _
  rw [h,higherFirstRecord_apply211]
  apply Prod.ext
  · funext j
    change E j ((Pi.single i v : I → V) j) + higherBlock211 F j 0 =
      (Pi.single i (E i v) : I → V) j
    by_cases hj : j=i <;> simp [hj]
  · exact map_zero _

#print axioms higherFirstBase_old216
end RectangularH3.FortyEight.SmallWide
