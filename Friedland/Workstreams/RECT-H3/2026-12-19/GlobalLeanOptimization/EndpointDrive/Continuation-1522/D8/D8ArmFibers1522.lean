import GaleArmFibers1522
import D8CoordRoster1522
namespace RectangularH3.D8Fibers1522
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def ix : Array (List (Fin 114)) := #[[0,1,2,3,4,5,6,7,8],[9,10,11,12,13,14,15,16,17],[18,19,20,21,22,23,24,25],[26,27,28,29,30,31,32,33,34],[35,36,37,38,39,40,41,42,43],[44,45,46,47,48,49,50,51],[52,53,54,55,56,57,58,59],[60,61,62,63,64,65,66,67,68],[69,70,71,72,73,74,75,76,77],[78,79,80,81,82,83,84,85,86],[87,88,89,90,91,92,93,94,95],[96,97,98,99,100,101,102,103,104],[105,106,107,108,109,110,111,112,113]]
private def iy : Array (List (Fin 114)) := #[[0,35,87],[1,44,52],[18,96,105],[26,45,53],[69,78,88],[36,89,97],[19,70,106],[46,79,98],[2,60,107],[3,37,54],[9,20,80],[10,27,90],[28,47,71],[38,72,108],[11,29,109],[12,55,73],[81,99,110],[30,61,91],[13,31,100],[14,39,62],[82,101,111],[4,40,63],[15,21,32],[5,56,64],[41,102,112],[48,57,83],[49,65,74],[84,92,113],[6,22,103],[16,33,75],[42,66,104],[17,23,76],[7,85,93],[24,34,94],[8,25,50],[58,67,95],[51,59,86],[43,68,77]]
def xr (i : Fin 13) : List (Fin 114) := ix[i.val]!
def yr (i : Fin 38) : List (Fin 114) := iy[i.val]!
theorem xr_nodup : ∀ i, (xr i).Nodup := by decide +kernel
theorem yr_nodup : ∀ i, (yr i).Nodup := by decide +kernel
private theorem xm : ∀ (i : Fin 13) (w : Fin 114), w ∈ xr i ↔ (cell w).2 = i := by
  decide +kernel
private theorem ym : ∀ (i : Fin 38) (w : Fin 114), w ∈ yr i ↔ (cell w).1 = i := by
  decide +kernel
theorem xr_exact (i : Fin 13) : (xr i).toFinset = supportRowFiber1522 e i := by
  ext w
  simp [supportRowFiber1522, retained_cell1458, xm]
theorem yr_exact (i : Fin 38) : (yr i).toFinset = supportColFiber1522 e i := by
  ext w
  simp [supportColFiber1522, retained_cell1458, ym]
#print axioms xr_exact
#print axioms yr_exact
end RectangularH3.D8Fibers1522
