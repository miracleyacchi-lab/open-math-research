import BandWindow0PhysicalData
import BandPairPilotRow95
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

private theorem win0_erase_right_one {x y z : ZMod 1009}
    (h : x*y=z) (ho : y=1) : x=z := by rw [← h, ho, mul_one]
private theorem win0_erase_left_one {x y z : ZMod 1009}
    (h : x*y=z) (ho : x=1) : y=z := by rw [← h, ho, one_mul]

theorem win0_X_literals (i : Fin 13) :
    pilot1395.coordX (95:Fin 135) i=win0XSmall i := by
  have h := literal_pair_pilot_row95 i (0:Fin 13)
  have hs : (pairPilotRow95.getD (13*i.val+0) 0 : ZMod 1009)=win0XSmall i := by
    fin_cases i <;> decide +kernel
  have h0 : pilot1395.coordY (95:Fin 135) (0:Fin 13)=1 := rfl
  change pilot1395.coordX (95:Fin 135) i * pilot1395.coordY (95:Fin 135) (0:Fin 13)
    = (pairPilotRow95.getD (13*i.val+0) 0 : ZMod 1009) at h
  exact (win0_erase_right_one h h0).trans hs

theorem win0_Y_literals (i : Fin 13) :
    pilot1395.coordY (95:Fin 135) i=win0YSmall i := by
  have h := literal_pair_pilot_row95 (0:Fin 13) i
  have hs : (pairPilotRow95.getD (13*0+i.val) 0 : ZMod 1009)=win0YSmall i := by
    fin_cases i <;> decide +kernel
  have h0 : pilot1395.coordX (95:Fin 135) (0:Fin 13)=1 := rfl
  change pilot1395.coordX (95:Fin 135) (0:Fin 13) * pilot1395.coordY (95:Fin 135) i
    = (pairPilotRow95.getD (13*0+i.val) 0 : ZMod 1009) at h
  exact (win0_erase_left_one h h0).trans hs


#print axioms win0_X_literals
#print axioms win0_Y_literals
end RectangularH3.LowDeficit.BAND
