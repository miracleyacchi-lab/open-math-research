import PaperLiftRank78
import Mathlib.LinearAlgebra.Quotient.Basic

/-! At fixed pair marks the invisible transitions are exactly the
labelwise intersections Kᵢ ∩ P, with no constraints among labels. -/
namespace RectangularH3.Paper
open Module
open scoped BigOperators
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def quotientLabels83 (P : Submodule K V) (Klabel : I → Submodule K V) :
    (∀ i, Klabel i) →ₗ[K] (I → V ⧸ P) :=
  LinearMap.pi fun i => ((P.mkQ).comp (Klabel i).subtype).comp (LinearMap.proj i)

def fixedSupportEquiv83 (P : Submodule K V) (Klabel : I → Submodule K V) :
    (∀ i, ↥(Klabel i ⊓ P)) ≃ₗ[K] LinearMap.ker (quotientLabels83 P Klabel) where
  toFun v := ⟨fun i => ⟨v i,(v i).property.1⟩, by
    apply LinearMap.mem_ker.mpr
    funext i
    change P.mkQ (v i : V) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr (v i).property.2⟩
  invFun v i := ⟨v.val i, (v.val i).property, by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    exact congrFun (LinearMap.mem_ker.mp v.property) i⟩
  left_inv v := funext fun i => Subtype.ext rfl
  right_inv v := Subtype.ext (funext fun i => Subtype.ext rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixedSupport_rank83 [Fintype I] [FiniteDimensional K V]
    (P : Submodule K V) (Klabel : I → Submodule K V) :
    finrank K (LinearMap.ker (quotientLabels83 P Klabel)) =
      ∑ i, finrank K (Klabel i ⊓ P : Submodule K V) := by
  rw [← (fixedSupportEquiv83 P Klabel).finrank_eq, Module.finrank_pi_fintype]

#print axioms fixedSupport_rank83
end RectangularH3.Paper
