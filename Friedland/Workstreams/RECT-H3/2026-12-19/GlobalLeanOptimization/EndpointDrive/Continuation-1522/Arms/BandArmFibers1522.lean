import GaleArmFibers1522
import BandCoordinateRoster1458
namespace RectangularH3.BandFibers1522
open RectangularH3.BandCoordinate1458 RectangularH3.Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def ix : Array (List (Fin 51)) := #[[0,1,2,3,4],[5,6,7,8],[9,10,11,12],[13,14,15],[16,17,18,19],[20,21,22,23],[24,25,26],[27,28,29,30],[31,32,33,34],[35,36,37,38],[39,40,41,42],[43,44,45,46],[47,48,49,50]]
private def iy : Array (List (Fin 51)) := #[[0,16,31,47],[5,13,24,32],[1,25,27,43],[6,9,35],[7,17,20,36],[21,37,44,48],[2,18,22,33],[19,23,45,49],[8,10,14,39],[3,11,26,34],[4,28,38,40],[29,41,46,50],[12,15,30,42]]
def xr (i : Fin 13) : List (Fin 51) := ix[i.val]!
def yr (i : Fin 13) : List (Fin 51) := iy[i.val]!
theorem xr_nodup : ∀ i, (xr i).Nodup := by decide +kernel
theorem yr_nodup : ∀ i, (yr i).Nodup := by decide +kernel
private theorem xm : ∀ (i : Fin 13) (w : Fin 51), w ∈ xr i ↔ (cell w).2 = i := by
  decide +kernel
private theorem ym : ∀ (i : Fin 13) (w : Fin 51), w ∈ yr i ↔ (cell w).1 = i := by
  decide +kernel
theorem xr_exact (i : Fin 13) : (xr i).toFinset = supportRowFiber1522 e i := by
  ext w
  simp [supportRowFiber1522, retained_cell1458, xm]
theorem yr_exact (i : Fin 13) : (yr i).toFinset = supportColFiber1522 e i := by
  ext w
  simp [supportColFiber1522, retained_cell1458, ym]
#print axioms xr_exact
#print axioms yr_exact
end RectangularH3.BandFibers1522
