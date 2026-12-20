import BandWindow0PhysicalAxes
import BandWindow0PhysicalCForm
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 1800
set_option maxHeartbeats 500000

def win0CRead : Matrix (Fin 24) (Fin 34) (ZMod 1009) :=
  win0CSmallForm win0XSmall win0YSmall pairPilotN

/-- The specialized proof applies the generic row identity without
reducing the tape or pair-basis data. -/
theorem win0_C_physical :
    (retainedArmRows (K:=ZMod 1009) (a:=13) (b:=13)
        (pilot1395.coordX (95:Fin 135)) (pilot1395.coordY (95:Fin 135)) *
      pairPilotN).submatrix win0ArmIndex id = win0CRead := by
  have hx : (pilot1395.coordX (95:Fin 135) : Fin 13 → ZMod 1009)=win0XSmall :=
    funext win0_X_literals
  have hy : (pilot1395.coordY (95:Fin 135) : Fin 13 → ZMod 1009)=win0YSmall :=
    funext win0_Y_literals
  exact (win0_C_form (pilot1395.coordX (95:Fin 135))
    (pilot1395.coordY (95:Fin 135)) pairPilotN).trans
    (congrArg₂ (fun X Y => win0CSmallForm X Y pairPilotN) hx hy)


#print axioms win0_C_physical
end RectangularH3.LowDeficit.BAND
