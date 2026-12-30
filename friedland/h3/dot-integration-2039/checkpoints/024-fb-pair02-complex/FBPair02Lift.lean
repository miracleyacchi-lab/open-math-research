import FBPair02Local
import FBAugmentLift
import Mathlib.Data.Complex.Basic
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBPair02Lift
open FBPhysicalPair02 FBPair02KernelV2 FBPair02Local
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- The original free-cell product entries over the integers. -/
def Aint : Matrix (Fin 71) (Fin 57) Int := fun l u =>
  (X l (freeI u) : Int) * Y l (freeJ u)
/-- The original receiver ordinary product entries over the integers. -/
def Bint : Matrix (Fin 20) (Fin 25) Int := fun l u => (RX l u : Int) * RY l 0
/-- Actual selected literal velocities, with the same owner/label branches
    and the same integer polynomial entries as the modular corrections. -/
def Cint (i : Fin 70) : Matrix (Fin 71) (Fin 25) Int :=
  if h : rowIndex i < 71 then
    fun l u => if l = (⟨rowIndex i,h⟩ : Fin 71) then (X l u : Int) else 0
  else
    fun l u => if u=owner (extraIndex i) then
      (X l (cellI (extraIndex i)) : Int) * Y l (cellJ (extraIndex i))
      else 0

theorem Amod : Aint.map (Int.castRingHom K) = A0 := by
  ext l u
  simp [Aint,A0]
theorem Bmod : Bint.map (Int.castRingHom K) = BT.transpose := by
  ext l u
  simp [Bint,BT]
theorem Cmod (i : Fin 70) : (Cint i).map (Int.castRingHom K) = Corr i := by
  ext l u
  rw [Matrix.map_apply]
  by_cases h : rowIndex i < 71
  · by_cases e : l = (⟨rowIndex i,h⟩ : Fin 71) <;> simp [Cint,Corr,h,e]
  · by_cases e : u=owner (extraIndex i) <;> simp [Cint,Corr,h,e]

/-- The exact physical local ordered-pair interpolation is onto over C,
    at the actual fixed integer source and receiver factor coordinates.
    This is the original V.4 local augmentation, before global bank linking. -/
theorem pair02Complex (R : Matrix (Fin 71) (Fin 25) ℂ) :
    ∃ Xfree : Matrix (Fin 57) (Fin 25) ℂ, ∃ Yrad : Matrix (Fin 71) (Fin 20) ℂ,
      ∃ l : Fin 70 → ℂ,
      Aint.map (Int.castRingHom ℂ)*Xfree + Yrad*Bint.map (Int.castRingHom ℂ) +
      (∑ i, l i • (Cint i).map (Int.castRingHom ℂ)) = R := by
  apply augmentFormula_lift_int (p:=1009) Aint Bint Cint _ R
  intro M
  simp only [Amod,Bmod,Cmod]
  exact pair02Augmented M

#print axioms Amod
#print axioms Bmod
#print axioms Cmod
#print axioms pair02Complex
end RectangularH3.FBOriginalV24.FBPair02Lift
