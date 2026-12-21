import BandCanonicalU1624
import BandFolded76To78Mark0To32232Entry
import BandFolded76To78Mark3To62232Entry
import BandFolded76To78Mark6To121703Entry

namespace RectangularH3.BandCoordinate.Mixed1522.Rows76v1703
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
def liftRow (r : Fin 2) : Fin 120 := ⟨76+r.val, by omega⟩
private theorem sameLeft0 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = S76T0.leftRow r j := by
  decide +kernel

private theorem sameLeft1 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = S76T3.leftRow r j := by
  decide +kernel

private theorem sameLeft2 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = N76T6.leftRow r j := by
  decide +kernel

theorem all_rows (r : Fin 2) : rowChecked1624 (liftRow r) := by
  intro t k
  by_cases hb0 : t.val < 3
  · let b : Fin 3 := ⟨t.val-0,by omega⟩
    have he : (⟨0+b.val,by omega⟩ : Ot) = t := by
      apply Fin.ext; change 0+(t.val-0)=t.val; omega
    have h := band_inverse_row76_marks0to3_2232 r b k
    dsimp only at h
    have hp := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (S76T0.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 76+r.val then 1 else 0)) he) h
    simp only [sameLeft0]
    exact hp
  by_cases hb1 : t.val < 6
  · let b : Fin 3 := ⟨t.val-3,by omega⟩
    have he : (⟨3+b.val,by omega⟩ : Ot) = t := by
      apply Fin.ext; change 3+(t.val-3)=t.val; omega
    have h := band_inverse_row76_marks3to6_2232 r b k
    dsimp only at h
    have hp := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (S76T3.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 76+r.val then 1 else 0)) he) h
    simp only [sameLeft1]
    exact hp
  let b : Fin 6 := ⟨t.val-6,by omega⟩
  have he : (⟨6+b.val,by omega⟩ : Ot) = t := by
    apply Fin.ext; change 6+(t.val-6)=t.val; omega
  have h := band_inverse_row76_marks6to12_1703 r b k
  dsimp only at h
  have hp := Eq.mp (congrArg (fun tt : Ot =>
    (∑ j : Dt × Qt, (N76T6.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
      (if 10*tt.val+k.val = 76+r.val then 1 else 0)) he) h
  simp only [sameLeft2]
  exact hp

#print axioms all_rows
end RectangularH3.BandCoordinate.Mixed1522.Rows76v1703
