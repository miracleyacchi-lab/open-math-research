import BandWindow0InitialSliceData
import G29PackedProductRow
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
private def c (i : Fin 13) : Nat := (#[1,163,942,740,511,84,1000,270,701,393,201,746,932] : Array Nat).getD i.val 0
private def u (i : Fin 13) (j : Fin 4) : Nat := (#[122,804,911,815,413,738,536,476,642,250,475,837,673,684,474,1001,943,998,814,379,461,15,490,26,729,634,89,955,859,90,9,760,268,293,492,492,763,215,229,276,944,752,29,73,555,932,898,48,429,706,702,227] : Array Nat).getD (4*i.val+j.val) 0
private def r (j : Fin 4) : Nat := (#[127,472,384,241] : Array Nat).getD j.val 0
private def q (j : Fin 4) : Nat := (#[4106,3792,3171,3646] : Array Nat).getD j.val 0
private def cols (j : Fin 4) : Fin 34 := Fin.castLE (by decide) j
private theorem hc (i : Fin 13) : win0SliceY 0 i = (c i : ZMod 1009) := by
  fin_cases i <;> rfl
private theorem hu (i : Fin 13) (j : Fin 4) :
    pairPilotN (3,i) (cols j) = (u i j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem hpack :
    (∑ i : Fin 13, c i * pack (2^26) (List.ofFn (u i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]; decide +kernel

/-- New physical A band for initial slice 0, retained row 2; AN and LA
are separate obligations and no hK completeness is inferred here. -/
theorem pilot_initial_slice0_row2_cols0to3_1331 (j : Fin 4) :
    win0SlicePhysical 0 2 (cols j) = win0SliceA 0 2 (cols j) := by
  have hcb : ∀ i, c i < 1009 := by decide +kernel
  have hub : ∀ i j, u i j < 1009 := by decide +kernel
  have hr : ∀ j, r j < 1009 := by decide +kernel
  have hq : ∀ j, r j + 1009 * q j < 2^26 := by decide +kernel
  have hraw (j : Fin 4) : (∑ i : Fin 13, c i * u i j) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 13, 1009 * 1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcb i)) (Nat.le_of_lt (hub i j))
      _ < _ := by simp
  have harm : win0ArmIndex (2 : Fin 24) = Sum.inl ⟨(3 : Fin 13),by decide⟩ := rfl
  rw [win0_slice_matrix_explicit,win0CSmallForm,harm]
  change (∑ i : Fin 13, win0SliceY 0 i * pairPilotN (3,i) (cols j)) = _
  simp only [hc,hu]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide) c u r q hraw hr hq hpack j
    _ = win0SliceA 0 2 (cols j) := by fin_cases j <;> rfl
#print axioms pilot_initial_slice0_row2_cols0to3_1331
end RectangularH3.LowDeficit.BAND
