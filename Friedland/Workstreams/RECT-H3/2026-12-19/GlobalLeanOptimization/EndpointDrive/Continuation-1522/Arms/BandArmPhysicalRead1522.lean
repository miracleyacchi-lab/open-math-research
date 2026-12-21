import GaleSparseArms1522
import BandArmRead1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458 RectangularH3.Gale
open Matrix
open scoped BigOperators

theorem sparse_selected_row1522 (s : Fin 17) (i : Fin 24) (k : Fin 34) :
    supportArm1522 e reducedN rawX rawY (.inr s) (armRow i) k =
    ∑ w : Fin 51, (wt s i w : ZMod 1009) * (nn w k : ZMod 1009) := by
  unfold wt supportArm1522
  cases armRow i with
  | inl a => simp [retained_cell1458, rawY, reducedN, apply_ite, ite_mul]
  | inr b => simp [retained_cell1458, rawX, reducedN, apply_ite, ite_mul]

theorem sparse_selected_zero1522 (s : Fin 17) (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr s) (fun b a => fullN.mulVec z (b,a))) :
    ∀ i : Fin 24, (∑ k : Fin 34,
      (∑ w : Fin 51, (wt s i w : ZMod 1009) * (nn w k : ZMod 1009)) * z k) = 0 := by
  intro i
  have p := congrFun (support_arm_of_armsZero1522 e reducedN rawX rawY (.inr s) z hz) (armRow i)
  simpa only [Matrix.mulVec, dotProduct, sparse_selected_row1522, Pi.zero_apply] using p

#print axioms sparse_selected_zero1522
end RectangularH3.BandCoordinate1522
