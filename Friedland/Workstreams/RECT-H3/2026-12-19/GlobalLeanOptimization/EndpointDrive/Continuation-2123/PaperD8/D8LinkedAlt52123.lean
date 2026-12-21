import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[183,701,680,366,128,696,122,603],#[767,628,153,519,149,985,294,335],#[499,104,323,194,142,617,261,118],#[685,98,334,526,385,147,827,759],#[326,287,335,522,47,304,879,268],#[435,353,25,267,531,620,984,625],#[620,622,871,612,187,549,323,157],#[849,436,488,377,369,459,539,470],#[56,347,757,219,133,772,302,141]]
private def qTab : Array (Array Nat) := #[#[11994,10982,11898,11294,12916,10203,11190,12114],#[10954,9066,11808,11389,12829,10420,9931,12491],#[13618,10851,12364,13847,14388,11503,10901,15620],#[12336,12443,14132,14382,15925,12251,13059,15272],#[13375,11535,13194,13444,14251,12357,12493,14567],#[11233,9910,11978,12554,12713,10848,10978,14024],#[12269,10227,11586,12671,12258,10006,10937,13639],#[10683,8930,11958,11609,12911,9652,9732,11899],#[10890,10637,12439,12178,12571,10423,9896,12877]]
private def invTab : Array (Array Nat) := #[#[638,583,380,970,95,242,708,753,0],#[78,264,626,684,101,307,485,686,0],#[378,54,144,155,335,488,103,952,0],#[42,925,499,72,976,314,623,933,0],#[185,47,837,405,844,849,680,982,0],#[770,984,764,306,539,221,547,894,0],#[862,53,761,872,386,32,51,43,0],#[218,336,117,168,141,241,297,434,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 5 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt5_actual2123 : linkedQ2018 * linkedAlt1920 5 = A := by
  ext i k
  exact alt_entry_of_pack2123 5 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt5_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 5).mulVec := by
  rw [linked_alt5_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt5_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 5)) 5 k = 0 := by
  rw [linked_alt5_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt5_actual2123
#print axioms linked_alt5_injective2123
#print axioms linked_alt5_annihilate2123
end RectangularH3.D8Arm1552
