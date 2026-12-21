import D8CoordFrame1522
import GaleArmFibers1522
namespace RectangularH3.D8Arm1552
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def dy : Array (List (Fin 114)) := #[[0,35,87],[1,44,52],[18,96,105],[26,45,53],[69,78,88],[36,89,97],[19,70,106],[46,79,98],[2,60,107],[3,37,54],[9,20,80],[10,27,90],[28,47,71],[38,72,108],[11,29,109],[12,55,73],[81,99,110],[30,61,91],[13,31,100],[14,39,62],[82,101,111],[4,40,63],[15,21,32],[5,56,64],[41,102,112],[48,57,83],[49,65,74],[84,92,113],[6,22,103],[16,33,75],[42,66,104],[17,23,76],[7,85,93],[24,34,94],[8,25,50],[58,67,95],[51,59,86],[43,68,77]]
def yr (i : Fin 38) : List (Fin 114) := dy[i.val]!
theorem yr_nodup : ∀ i, (yr i).Nodup := by decide +kernel
private theorem ymem : ∀ (i : Fin 38) (w : Fin 114), w ∈ yr i ↔ (cell w).1=i := by decide +kernel
theorem yr_exact (i : Fin 38) : (yr i).toFinset = supportColFiber1522 e i := by
  ext w
  simp [supportColFiber1522, retained_cell1458, ymem]
#print axioms yr_exact

end RectangularH3.D8Arm1552
