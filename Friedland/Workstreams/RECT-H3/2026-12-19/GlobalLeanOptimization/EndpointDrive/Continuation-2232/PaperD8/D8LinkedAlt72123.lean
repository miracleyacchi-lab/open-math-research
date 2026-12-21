import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[165,522,55,712,428,620,206,372],#[646,217,785,1004,610,510,508,367],#[60,165,421,469,627,793,337,931],#[128,757,9,836,930,43,726,420],#[963,830,396,873,311,484,948,771],#[116,747,147,710,691,845,470,946],#[978,334,315,912,538,798,996,191],#[994,245,489,555,620,826,844,862],#[314,150,977,362,79,481,590,417]]
private def qTab : Array (Array Nat) := #[#[12632,13050,10554,8869,10631,10929,11574,12503],#[12449,13236,10785,8753,10056,9756,11067,11572],#[15364,15543,13465,11399,13338,12134,11916,13730],#[14500,15374,12942,11301,14271,12656,12476,14919],#[14347,15180,12356,10224,13587,12551,12557,14453],#[13636,12979,10736,10171,11662,10670,11267,12822],#[12198,14216,11462,8883,12257,10890,10887,12924],#[11923,11530,10738,9809,10712,9961,11022,12116],#[12008,14035,11228,10347,11336,10215,11765,13224]]
private def invTab : Array (Array Nat) := #[#[249,635,326,155,55,166,498,309,0],#[637,736,726,485,342,653,611,793,0],#[869,725,273,997,790,439,19,596,0],#[524,985,767,100,856,85,748,564,0],#[24,556,99,568,979,592,27,433,0],#[479,857,931,562,253,213,644,729,0],#[825,988,284,381,479,436,396,727,0],#[311,886,564,154,503,3,224,48,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 7 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt7_actual2123 : linkedQ2018 * linkedAlt1920 7 = A := by
  ext i k
  exact alt_entry_of_pack2123 7 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt7_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 7).mulVec := by
  rw [linked_alt7_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt7_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 7)) 7 k = 0 := by
  rw [linked_alt7_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt7_actual2123
#print axioms linked_alt7_injective2123
#print axioms linked_alt7_annihilate2123
end RectangularH3.D8Arm1552
