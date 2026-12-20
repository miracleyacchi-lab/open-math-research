import Mathlib.RingTheory.Localization.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

namespace RectangularH3.Gap2Legacy
noncomputable section
local instance : Fact (1 < (1009 : ℕ)) := ⟨by decide⟩

abbrev gap2Denoms : Submonoid ℤ :=
  (IsUnit.submonoid (ZMod 1009)).comap (Int.castRingHom (ZMod 1009))

abbrev Gap2Local := Localization gap2Denoms

def gap2Residue : Gap2Local →+* ZMod 1009 :=
  IsLocalization.lift (M := gap2Denoms) (g := Int.castRingHom (ZMod 1009))
    (fun u => u.property)

private theorem gap2ComplexUnits (u : gap2Denoms) :
    IsUnit (Int.castRingHom ℂ (u : ℤ)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  change ((u : ℤ) : ℂ) = 0 at h
  have hz : (u : ℤ) = 0 := Int.cast_eq_zero.mp h
  have hu : IsUnit (Int.castRingHom (ZMod 1009) (u : ℤ)) := u.property
  exact hu.ne_zero (by simp [hz])

def gap2Complex : Gap2Local →+* ℂ :=
  IsLocalization.lift (M := gap2Denoms) (g := Int.castRingHom ℂ) gap2ComplexUnits

theorem gap2Complex_injective : Function.Injective gap2Complex := by
  apply (IsLocalization.lift_injective_iff (M := gap2Denoms) gap2ComplexUnits).2
  intro x y
  constructor
  · intro h
    simpa only [gap2Complex, IsLocalization.lift_eq] using congrArg gap2Complex h
  · intro h
    exact congrArg (algebraMap ℤ Gap2Local) (Int.cast_injective h)

theorem gap2_det_complex_of_residue {n : Nat} (A : Matrix (Fin n) (Fin n) Gap2Local)
    (h : (A.map gap2Residue).det ≠ 0) :
    (A.map gap2Complex).det ≠ 0 := by
  intro hz
  change (gap2Complex.mapMatrix A).det = 0 at hz
  rw [← RingHom.map_det] at hz
  have he : A.det = 0 := gap2Complex_injective (hz.trans (map_zero gap2Complex).symm)
  apply h
  change (gap2Residue.mapMatrix A).det = 0
  rw [← RingHom.map_det, he, map_zero]

#print axioms gap2_det_complex_of_residue
end
end RectangularH3.Gap2Legacy
