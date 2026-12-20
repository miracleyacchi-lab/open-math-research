import ElevenNonself13Cert

namespace RectangularH3.ElevenCore
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
def e13S : Matrix (Fin 5) (Fin 8) (ZMod 1009) :=
  ![![770, 741, 473, 455, 487, 870, 76, 184],
    ![71, 217, 351, 551, 603, 403, 446, 253],
    ![380, 725, 441, 395, 452, 938, 69, 899],
    ![337, 817, 500, 274, 292, 276, 676, 658],
    ![921, 429, 660, 822, 838, 793, 983, 406]]

def e13G : Matrix (Fin 8) (Fin 3) (ZMod 1009) :=
  ![![383, 80, 559],
    ![912, 671, 125],
    ![686, 61, 44],
    ![677, 194, 81],
    ![852, 143, 676],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]]

def e13GS : Matrix (Fin 3) (Fin 8) (ZMod 1009) :=
  ![![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

def e13GD : Matrix (Fin 8) (Fin 5) (ZMod 1009) :=
  ![![552, 504, 694, 970, 379],
    ![744, 17, 794, 645, 452],
    ![506, 914, 291, 520, 639],
    ![980, 652, 552, 492, 527],
    ![15, 639, 868, 983, 569],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

theorem e13_source_physical_entry (j : Fin 5) (u : Fin 8) :
    e13S j u=e13X j u*e13Y j := by
  fin_cases j <;> fin_cases u <;> decide

theorem e13_source_products_right : e13S * e13GD = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e13_source_quotient : e13S * e13G = 0 ∧ e13GS * e13G = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem e13_source_selected_row (i : Fin 6) :
    ∃ j, e13G (Fin.castLE (by decide) i) j ≠ 0 := by
  fin_cases i <;> decide

#print axioms e13_source_products_right
#print axioms e13_source_selected_row
end RectangularH3.ElevenCore
