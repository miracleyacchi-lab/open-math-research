import BandCanonicalU1624
import BandFolded88To90Mark0To61703Entry
import BandFolded88To90Mark6To92320Entry
import BandFolded88To90Mark9To122320Entry

namespace RectangularH3.BandCoordinate.Mixed1522.Rows88v1703
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
def liftRow (r : Fin 2) : Fin 120 := ⟨88+r.val, by omega⟩
private theorem sameLeft0 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = N88T0.leftRow r j := by
  decide +kernel

private theorem sameLeft1 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = S88T6.leftRow r j := by
  decide +kernel

private theorem sameLeft2 : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = S88T9.leftRow r j := by
  decide +kernel

theorem all_rows (r : Fin 2) : rowChecked1624 (liftRow r) := by
  intro t k
  by_cases hb0 : t.val < 6
  · let b : Fin 6 := ⟨t.val-0,by omega⟩
    have he : (⟨0+b.val,by omega⟩ : Ot) = t := by
      apply Fin.ext; change 0+(t.val-0)=t.val; omega
    have h := band_inverse_row88_marks0to6_1703 r b k
    dsimp only at h
    have hp := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N88T0.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 88+r.val then 1 else 0)) he) h
    simp only [sameLeft0]
    exact hp
  by_cases hb1 : t.val < 9
  · let b : Fin 3 := ⟨t.val-6,by omega⟩
    have he : (⟨6+b.val,by omega⟩ : Ot) = t := by
      apply Fin.ext; change 6+(t.val-6)=t.val; omega
    have h := band_inverse_row88_marks6to9_2320 r b k
    dsimp only at h
    have hp := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (S88T6.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 88+r.val then 1 else 0)) he) h
    simp only [sameLeft1]
    exact hp
  let b : Fin 3 := ⟨t.val-9,by omega⟩
  have he : (⟨9+b.val,by omega⟩ : Ot) = t := by
    apply Fin.ext; change 9+(t.val-9)=t.val; omega
  have h := band_inverse_row88_marks9to12_2320 r b k
  dsimp only at h
  have hp := Eq.mp (congrArg (fun tt : Ot =>
    (∑ j : Dt × Qt, (S88T9.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
      (if 10*tt.val+k.val = 88+r.val then 1 else 0)) he) h
  simp only [sameLeft2]
  exact hp

#print axioms all_rows
end RectangularH3.BandCoordinate.Mixed1522.Rows88v1703
