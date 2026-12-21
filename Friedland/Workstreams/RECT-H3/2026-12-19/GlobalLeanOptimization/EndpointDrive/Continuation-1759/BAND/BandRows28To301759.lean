import BandCanonicalU1624
import BandFolded28To30Mark0To61703Entry
import BandFolded28To30Mark6To91759Entry
import BandFolded28To30Mark9To121759Entry

namespace RectangularH3.BandCoordinate.Mixed1522.Rows28v1759
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
def liftRow (r : Fin 2) : Fin 120 := ⟨28+r.val, by omega⟩
private theorem sameLeftFirst : ∀ (r : Fin 2) (j : Dt × Qt), canonU1624 (liftRow r) j = N28T0.leftRow r j := by
  decide +kernel
private theorem sameLeft : ∀ (r : Fin 2) (j : Dt × Qt), canonU1624 (liftRow r) j = N28T6.leftRow r j := by
  decide +kernel

private theorem sameLeftLast : ∀ (r : Fin 2) (j : Dt × Qt), canonU1624 (liftRow r) j = N28T9.leftRow r j := by
  decide +kernel

theorem all_rows (r : Fin 2) : rowChecked1624 (liftRow r) := by
  intro t k
  by_cases ht : t.val < 6
  · let b : Fin 6 := ⟨t.val,ht⟩
    have he : (⟨0+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 0+t.val = t.val; omega
    have h := band_inverse_row28_marks0to6_1703 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N28T0.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 28+r.val then 1 else 0)) he) h
    simp only [sameLeftFirst]
    exact h'
  by_cases ht9 : t.val < 9
  · let b : Fin 3 := ⟨t.val-6,by omega⟩
    have he : (⟨6+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 6+(t.val-6)=t.val; omega
    have h := band_inverse_row28_marks6to9_1759 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N28T6.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 28+r.val then 1 else 0)) he) h
    simp only [sameLeft]
    exact h'

  · let b : Fin 3 := ⟨t.val-9,by omega⟩
    have he : (⟨9+b.val,by omega⟩ : Ot) = t := by apply Fin.ext; change 9+(t.val-9)=t.val; omega
    have h := band_inverse_row28_marks9to12_1759 r b k
    dsimp only at h
    have h' := Eq.mp (congrArg (fun tt : Ot =>
      (∑ j : Dt × Qt, (N28T9.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =
        (if 10*tt.val+k.val = 28+r.val then 1 else 0)) he) h
    simp only [sameLeftLast]
    exact h'

#print axioms all_rows
end RectangularH3.BandCoordinate.Mixed1522.Rows28v1759
