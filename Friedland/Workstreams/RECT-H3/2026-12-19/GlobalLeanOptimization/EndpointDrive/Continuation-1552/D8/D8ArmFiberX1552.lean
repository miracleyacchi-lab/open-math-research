import D8CoordFrame1522
import GaleArmFibers1522
namespace RectangularH3.D8Arm1552
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def dx : Array (List (Fin 114)) := #[[0,1,2,3,4,5,6,7,8],[9,10,11,12,13,14,15,16,17],[18,19,20,21,22,23,24,25],[26,27,28,29,30,31,32,33,34],[35,36,37,38,39,40,41,42,43],[44,45,46,47,48,49,50,51],[52,53,54,55,56,57,58,59],[60,61,62,63,64,65,66,67,68],[69,70,71,72,73,74,75,76,77],[78,79,80,81,82,83,84,85,86],[87,88,89,90,91,92,93,94,95],[96,97,98,99,100,101,102,103,104],[105,106,107,108,109,110,111,112,113]]
def xr (i : Fin 13) : List (Fin 114) := dx[i.val]!
theorem xr_nodup : ∀ i, (xr i).Nodup := by decide +kernel
private theorem xmem : ∀ (i : Fin 13) (w : Fin 114), w ∈ xr i ↔ (cell w).2=i := by decide +kernel
theorem xr_exact (i : Fin 13) : (xr i).toFinset = supportRowFiber1522 e i := by
  ext w
  simp [supportRowFiber1522, retained_cell1458, xmem]
#print axioms xr_exact

end RectangularH3.D8Arm1552
