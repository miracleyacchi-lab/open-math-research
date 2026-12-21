import BandCanonicalU1624
import BandFolded1To2Mark0To21552Entry
import BandFolded1To2Mark2To121624Entry

namespace RectangularH3.BandCoordinate.Mixed1522.Rows1v1703
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
def liftRow (r : Fin 1) : Fin 120 := ⟨1+r.val, by omega⟩
private theorem sameLeft : ∀ (r : Fin 1) (j : Dt × Qt), canonU1624 (liftRow r) j = N1T2.leftRow r j := by
  decide +kernel
private theorem sameLeftOld : ∀ (r : Fin 1) (j : Dt × Qt), canonU1624 (liftRow r) j = R1T0.leftRow r j := by
  decide +kernel

theorem all_rows (r : Fin 1) : rowChecked1624 (liftRow r) := by
  intro t k
  by_cases ht : t.val < 2
  · let b : Fin 2 := ⟨t.val,ht⟩
    have he : (⟨0+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 0+t.val = t.val; omega
    have h := band_inverse_row1_marks0to2_1552 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (R1T0.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 1+r.val then 1 else 0)) he) h
    simp only [sameLeftOld]
    exact h'
  · let b : Fin 10 := ⟨t.val-2,by omega⟩
    have he : (⟨2+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 2+(t.val-2)=t.val; omega
    have h := band_inverse_row1_marks2to12_1624 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N1T2.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 1+r.val then 1 else 0)) he) h
    simp only [sameLeft]
    exact h'

#print axioms all_rows
end RectangularH3.BandCoordinate.Mixed1522.Rows1v1703
