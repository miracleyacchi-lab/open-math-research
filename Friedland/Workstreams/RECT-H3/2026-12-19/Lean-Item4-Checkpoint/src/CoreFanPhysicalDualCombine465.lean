import Mathlib.RingTheory.Derivation.Basic

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

/-- Only Kronecker 0/1 derivations need to be extended through the
coefficient tower. Arbitrary ambient prescribed values are combined
afterwards over the ambient field. -/
theorem physical_dual_combine465 {C K I : Type*}
    [Field C] [Field K] [Algebra C K] [Fintype I] [DecidableEq I]
    (x : I → K) (d : I → Derivation C K K)
    (hd : ∀ i j, d i (x j) = if i=j then 1 else 0) :
    ∀ y : I → K, ∃ D : Derivation C K K, ∀ j, D (x j) = y j := by
  intro y
  refine ⟨∑ i, y i • d i, fun j => ?_⟩
  let F : Derivation C K K →+ K :=
    { toFun := fun (A : Derivation C K K) => A (x j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change F (∑ i, y i • d i) = y j
  rw [map_sum]
  change (∑ i, (y i • d i) (x j)) = y j
  simp [Derivation.smul_apply,hd,smul_eq_mul,mul_ite]

#print axioms physical_dual_combine465
end RectangularH3.FortyEight.SmallWide
