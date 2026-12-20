import G29OrdinaryFastPoints
import G29OrdinaryFastNumeric608N8
import Mathlib.Tactic.FinCases
namespace RectangularH3.External.G29
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem fastTrialIndex0_608_8 : ∀ j : Fin 8,
    fastPointPair01 0 (608+j.val) = fastTrialPairs0_608_8[j.val]! := by decide +kernel
theorem fastTrialIndex1_608_8 : ∀ j : Fin 8,
    fastPointPair01 1 (608+j.val) = fastTrialPairs1_608_8[j.val]! := by decide +kernel

private theorem accepted_pair (k : Nat) (pairs : List (Nat × Nat)) (j : Fin 8)
    (sz : pairs.length = 8)
    (h : pairs.all (fun z => ordinaryDotNatFast01 k z.1 z.2 == 0) = true) :
    ordinaryDotNatFast01 k (pairs[j.val]!).1 (pairs[j.val]!).2 = 0 := by
  have hj : j.val < pairs.length := sz.symm ▸ j.isLt
  rw [getElem!_pos pairs j.val hj]
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ (List.getElem_mem hj))

theorem ordinaryFastZero608N8 (k : Fin 2) (j : Fin 8) :
    ordinaryDotNatFast01 k.val (fastPointPair01 k.val (608+j.val)).1
      (fastPointPair01 k.val (608+j.val)).2 = 0 := by
  fin_cases k
  · change ordinaryDotNatFast01 0 (fastPointPair01 0 (608+j.val)).1
      (fastPointPair01 0 (608+j.val)).2 = 0
    rw [fastTrialIndex0_608_8]
    exact accepted_pair 0 _ j rfl fastTrialZero0_608_8
  · change ordinaryDotNatFast01 1 (fastPointPair01 1 (608+j.val)).1
      (fastPointPair01 1 (608+j.val)).2 = 0
    rw [fastTrialIndex1_608_8]
    exact accepted_pair 1 _ j rfl fastTrialZero1_608_8

#print axioms ordinaryFastZero608N8
end RectangularH3.External.G29
