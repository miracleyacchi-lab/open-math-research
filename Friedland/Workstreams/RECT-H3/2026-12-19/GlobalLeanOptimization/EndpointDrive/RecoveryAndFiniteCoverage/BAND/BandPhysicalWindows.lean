import BandActualFront
import Mathlib.Tactic.Ring

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix

/-- Exact late third-mark readback, including zero coefficients outside the
recorded support. The label is c+j, never a fresh independent mark. -/
theorem EndpointInput.coordZ_on_window (e : EndpointInput) (j : Nat)
    (hj : j < e.windowCount) (hlabel : e.c+j < e.r) (i : Fin e.c) :
    e.coordZ ⟨e.c+j,hlabel⟩ i =
      if e.winStart j ≤ i.val ∧ i.val < e.winEnd j then
        (e.bandWeight j i.val : ZMod 1009) else 0 := by
  simp [EndpointInput.coordZ, hj]

/-- Contraction on a later marked point commutes with the finite weighted sum
of slices. This identifies the C*V equation used in the real BAND window. -/
theorem contraction_of_weighted_slices
    {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (x : I → K) (z : J → K) (u : I → J → K) :
    (∑ i, ∑ j, (x i * z j) * u i j) =
      ∑ j, z j * ∑ i, x i * u i j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The omitted first contraction is forced by the actual radial equation,
because the paired mark has first coordinate 1. -/
theorem omitted_arm_zero
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (x contraction : I → K) (i₀ : I) (hx : x i₀ = 1)
    (radial : (∑ i : I, x i * contraction i) = 0)
    (other : ∀ i : I, i ≠ i₀ → contraction i = 0) :
    contraction i₀ = 0 := by
  rw [Finset.sum_eq_single i₀] at radial
  · simpa only [hx, one_mul] using radial
  · intro i _ hi
    simp [other i hi]
  · intro hi
    exact (hi (Finset.mem_univ i₀)).elim

#print axioms EndpointInput.coordZ_on_window
#print axioms contraction_of_weighted_slices
#print axioms omitted_arm_zero
end RectangularH3.LowDeficit.BAND
