import D8ArmFiberX1552
import D8ArmFiberY1552
import PackedMatMul1312
namespace RectangularH3.D8Arm1552
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
abbrev beta : Nat := 67108864
abbrev ArmIndex := Fin 12 ⊕ Fin 37
def armRow (r : Fin 49) : Fin 13 ⊕ Fin 38 :=
  (finSumFinEquiv.symm r : ArmIndex).elim (fun i => .inl i.succ) (fun j => .inr j.succ)
def physNat (m : Fin 57) (r : Fin 49) (k : Fin 57) : Nat :=
  (armRow r).elim
    (fun i => ((xr i).map fun w => y m (cell w).1 * nn w k).sum)
    (fun j => ((yr j).map fun w => x m (cell w).2 * nn w k).sum)
def rawMark (m : Fin 57) : Fin 437 := labelEquiv (.inr m)
theorem phys_read1552 (m : Fin 57) (i : Fin 49) (k : Fin 57) :
    supportArm1522 e reducedN actualX actualY (rawMark m) (armRow i) k =
      (physNat m i k : ZMod 1009) := by
  rw [supportArm_list1522 e reducedN actualX actualY (rawMark m) (armRow i) k
    xr yr xr_exact yr_exact xr_nodup yr_nodup]
  cases h : armRow i with
  | inl a =>
      simp only [physNat,h,Sum.elim_inl,retained_cell1458,actualY,rawMark,Equiv.symm_apply_apply,
        rawY,Int.cast_natCast,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,reducedN]
  | inr b =>
      simp only [physNat,h,Sum.elim_inr,retained_cell1458,actualX,rawMark,Equiv.symm_apply_apply,
        rawX,Int.cast_natCast,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,reducedN]
theorem selected_zero1552 (m : Fin 57) (v : Fin 57 → ZMod 1009)
    (hv : armsZero1422 actualX actualY (rawMark m) (fun j i => fullN.mulVec v (j,i))) (i : Fin 49) :
    (∑ k : Fin 57, (physNat m i k : ZMod 1009) * v k) = 0 := by
  have hz := support_arm_of_armsZero1522 e reducedN actualX actualY (rawMark m) v hv
  have ht := congrFun hz (armRow i)
  simpa only [Matrix.mulVec,dotProduct,phys_read1552,Pi.zero_apply] using ht
#print axioms phys_read1552
#print axioms selected_zero1552

end RectangularH3.D8Arm1552
