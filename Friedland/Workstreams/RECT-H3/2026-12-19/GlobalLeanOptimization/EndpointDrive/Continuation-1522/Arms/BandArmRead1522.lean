import BandCoordinatePairData1458
import PackedMatMul1312
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
abbrev beta := 67108864
abbrev AIndex := Fin 12 ⊕ Fin 12
def armRow (i : Fin 24) : Fin 13 ⊕ Fin 13 :=
  (finSumFinEquiv.symm i : AIndex).elim (fun a => .inl a.succ) (fun b => .inr b.succ)
def wt (s : Fin 17) (i : Fin 24) (w : Fin 51) : Nat :=
  (armRow i).elim
    (fun a => if (cell w).2 = a then y s (cell w).1 else 0)
    (fun b => if (cell w).1 = b then x s (cell w).2 else 0)
private theorem xbound : ∀ (i : Fin 17) (j : Fin 13), x i j ≤ 1023 := by decide +kernel
private theorem ybound : ∀ (i : Fin 17) (j : Fin 13), y i j ≤ 1023 := by decide +kernel
theorem wt_bound (s : Fin 17) (i : Fin 24) (w : Fin 51) : wt s i w ≤ 1023 := by
  unfold wt
  cases armRow i with
  | inl a => simp only [Sum.elim_inl]; split <;> first | exact ybound _ _ | decide
  | inr b => simp only [Sum.elim_inr]; split <;> first | exact xbound _ _ | decide
theorem nn_bound (w : Fin 51) (k : Fin 34) : nn w k ≤ 1023 := by
  have h : nn w k < 1009 := Nat.mod_lt _ (by decide)
  omega
theorem raw_fit (s : Fin 17) (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, wt s i w * nn w k) < beta := by
  calc
    _ ≤ ∑ _w : Fin 51, 1023 * 1023 := by
      apply Finset.sum_le_sum
      intro w _
      exact Nat.mul_le_mul (wt_bound s i w) (nn_bound w k)
    _ < beta := by decide +kernel

end RectangularH3.BandCoordinate1522
