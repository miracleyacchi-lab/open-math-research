import BandSlice0PhysicalTail1353
import G29PackedProductRow
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
private def c (i : Fin 13) : Nat := (#[1,163,942,740,511,84,1000,270,701,393,201,746,932] : Array Nat).getD i.val 0
private def u (i : Fin 13) (j : Fin 10) : Nat := (#[540,308,896,282,711,575,91,833,94,983,921,225,86,915,246,279,523,85,101,640,776,589,372,385,56,52,770,406,260,669,91,231,916,293,17,503,214,321,361,288,830,15,226,726,564,894,710,642,56,796,859,499,988,254,728,480,11,287,775,348,546,67,885,720,398,960,533,369,755,994,466,709,944,706,812,58,922,707,829,118,589,885,809,43,363,880,318,337,297,16,965,953,196,291,142,783,636,20,171,951,1002,256,987,807,596,305,225,238,380,383,175,1002,474,19,141,797,454,714,653,852,934,748,154,141,834,159,26,356,869,219] : Array Nat).getD (i.val*10+j.val) 0
private def q (j : Fin 10) : Nat := (#[4075,3530,3688,2462,2364,3636,2969,2679,3221,3679] : Array Nat).getD j.val 0
private def r (_ : Fin 10) : Nat := 0
private theorem c_actual (i : Fin 13) : win0SliceY 0 i = (c i : ZMod 1009) := by fin_cases i <;> rfl
private theorem u_actual (i : Fin 13) (j : Fin 10) :
    win0K 0 (win0PairFreeArm 0 i) j = (u i j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem hcheck :
    (∑ i : Fin 13, c i * pack (2^26) (List.ofFn (u i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

/-- Actual initial-slice row annihilation, using the localized physical free
interval and the existing modular packing checker. -/
theorem initial_slice0_physical_AN_row10_1353 (j : Fin 10) :
    (win0SlicePhysical 0 * win0K 0) 10 j = 0 := by
  have hc : ∀ i, c i < 1009 := by decide +kernel
  have hu : ∀ i j, u i j < 1009 := by decide +kernel
  have hr : ∀ j, r j < 1009 := by decide +kernel
  have hq : ∀ j, r j + 1009*q j < 2^26 := by decide +kernel
  have hb (j : Fin 10) : (∑ i : Fin 13, c i * u i j) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 13, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hc i)) (Nat.le_of_lt (hu i j))
      _ < _ := by simp
  rw [win0_slice_matrix_explicit,Matrix.mul_apply]
  change (∑ f : Fin 34, win0CSmallForm (win0SliceX 0) (win0SliceY 0) pairPilotN
    (⟨10+(0 : Fin 2).val,by decide⟩ : Fin 24) f * win0K 0 f j) = 0
  simp_rw [band_pureC_tail_arm,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [c_actual,u_actual]
  exact zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
    c u r q hb hr hq hcheck j
#print axioms initial_slice0_physical_AN_row10_1353
end RectangularH3.LowDeficit.BAND
