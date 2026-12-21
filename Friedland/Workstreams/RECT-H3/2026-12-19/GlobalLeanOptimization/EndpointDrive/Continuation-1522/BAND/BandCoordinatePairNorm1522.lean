import BandCoordinatePairReceipts1522
import BandCoordinateNormPacked1458
namespace RectangularH3.BandCoordinate1458
open Matrix
def A1522 : Matrix (Fin 17) (Fin 51) (ZMod 1009) := physical
set_option maxHeartbeats 140000 in
theorem coefNorm1522 (i : Fin 17) (w : Fin 51) :
    (L1522 * A1522) i w =
      (rhs i w : ZMod 1009) :=
  Eq.trans (Matrix.mul_apply (M:=L1522) (N:=A1522) (i:=i) (k:=w)) (normalization_packed1458 i w)
set_option maxHeartbeats 140000 in
theorem normTyped1522 (i : Fin 17) (j : Fin 17 ⊕ Fin 34) :
    (L1522 * A1522) i (columnEquiv j) =
      j.elim (fun q => (1 : Matrix (Fin 17) (Fin 17) (ZMod 1009)) i q)
        (fun f => -reducedN (columnEquiv (.inl i)) f) := by
  cases j with
  | inl q => exact (coefNorm1522 i (columnEquiv (.inl q))).trans (resPivot1522 i q)
  | inr f => exact (coefNorm1522 i (columnEquiv (.inr f))).trans (resFree1522 i f)
#print axioms normTyped1522
end RectangularH3.BandCoordinate1458
