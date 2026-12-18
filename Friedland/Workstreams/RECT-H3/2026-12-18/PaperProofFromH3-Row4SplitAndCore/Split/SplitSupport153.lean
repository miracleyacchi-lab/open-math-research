import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.SmallWide.SplitReverse153

open Submodule Matrix

section
variable {F I J S : Type*} [Field F]

def onLabels (T : Set I) : Submodule F (I → F) where
  carrier := {w | ∀ i, i ∉ T → w i=0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i+y i=0
    rw [hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro r x hx i hi
    change r*x i=0
    rw [hx i hi,mul_zero]

/-- In one receiver seat a tail's core combinations are independent of
the ordinary term and all unit coefficient derivatives, which occupy
distinct labels outside the reserved core. -/
theorem units_and_tail_independent [Fintype I] [DecidableEq I]
    (e : J ↪ I) (T : Set I) (tail : S → I → F) (htail : LinearIndependent F tail)
    (hsupport : ∀ j,tail j ∈ onLabels T)
    (hout : ∀ j,e j ∉ T) :
    LinearIndependent F (Sum.elim (fun j => (Pi.single (e j) (1:F) : I→F)) tail) := by
  classical
  let u : J → I → F := fun j => Pi.single (e j) 1
  have hu : LinearIndependent F u := by
    simpa [u,Function.comp_def,Pi.basisFun_apply] using
      ((Pi.basisFun F I).linearIndependent.comp e e.injective)
  have h1 : span F (Set.range u) ≤ onLabels (Set.range e) := by
    rw [span_le]
    rintro a ⟨j,rfl⟩ i hi
    have hne : i ≠ e j := fun h => hi ⟨j,h.symm⟩
    change (Pi.single (e j) (1:F) : I→F) i = 0
    simp [hne]
  have h2 : span F (Set.range tail) ≤ onLabels T := by
    rw [span_le]
    rintro a ⟨j,rfl⟩
    exact hsupport j
  apply hu.sum_type htail
  rw [Submodule.disjoint_def]
  intro w hw hv
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact h2 hv (e j) (hout j)
  · exact h1 hw i hi

/-- The coefficient synthesis matrix used in the receiver proof is
injective; it does not silently replace the tail combinations by units. -/
theorem slot_coeff_matrix_injective [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype S] (e : J ↪ I) (T : Set I) (tail : S → I→F)
    (htail : LinearIndependent F tail)
    (hsupport : ∀ j,tail j ∈ onLabels T) (hout : ∀ j,e j ∉ T) :
    Function.Injective (Matrix.of (fun i (a : J ⊕ S) =>
      Sum.elim (fun j => (Pi.single (e j) (1:F) : I→F)) tail a i)).mulVec := by
  apply Matrix.mulVec_injective_iff.mpr
  exact units_and_tail_independent e T tail htail hsupport hout

end

#print axioms units_and_tail_independent
#print axioms slot_coeff_matrix_injective

end RectangularH3.SmallWide.SplitReverse153
