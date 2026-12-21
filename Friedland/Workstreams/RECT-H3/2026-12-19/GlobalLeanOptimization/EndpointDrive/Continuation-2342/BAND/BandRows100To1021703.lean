import BandCanonicalU1624
import BandFolded100To102Mark0To61703Entry
import BandFolded100To102Mark6To121703Entry

namespace RectangularH3.BandCoordinate.Mixed1522.Rows100v1703
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
def liftRow (r : Fin 2) : Fin 120 := ⟨100+r.val, by omega⟩
private theorem sameLeftFirst : ∀ (r : Fin 2) (j : Dt × Qt), canonU1624 (liftRow r) j = N100T0.leftRow r j := by
  decide +kernel
private theorem sameLeft : ∀ (r : Fin 2) (j : Dt × Qt), canonU1624 (liftRow r) j = N100T6.leftRow r j := by
  decide +kernel

theorem all_rows (r : Fin 2) : rowChecked1624 (liftRow r) := by
  intro t k
  by_cases ht : t.val < 6
  · let b : Fin 6 := ⟨t.val,ht⟩
    have he : (⟨0+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 0+t.val = t.val; omega
    have h := band_inverse_row100_marks0to6_1703 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N100T0.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 100+r.val then 1 else 0)) he) h
    simp only [sameLeftFirst]
    exact h'
  · let b : Fin 6 := ⟨t.val-6,by omega⟩
    have he : (⟨6+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 6+(t.val-6)=t.val; omega
    have h := band_inverse_row100_marks6to12_1703 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N100T6.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 100+r.val then 1 else 0)) he) h
    simp only [sameLeft]
    exact h'

#print axioms all_rows
end RectangularH3.BandCoordinate.Mixed1522.Rows100v1703
