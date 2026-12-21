import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[549,643,126,4,63,511,388,10],#[356,232,486,522,416,887,859,537],#[392,277,168,83,186,361,698,383],#[524,621,43,559,451,190,607,741],#[499,75,468,526,325,245,286,448],#[414,757,767,620,270,384,859,456],#[721,582,897,201,583,69,646,370],#[638,1007,567,611,125,979,500,776],#[796,71,233,575,760,191,782,271]]
private def qTab : Array (Array Nat) := #[#[11624,12527,12658,13907,12149,13296,11755,12483],#[10742,10960,12812,13278,12078,12135,11071,11728],#[12426,13403,15237,14426,13318,14558,14902,12847],#[12923,13606,15466,15893,15546,14451,14242,14397],#[13086,13403,14642,15520,14116,14152,13511,13731],#[12106,11848,13332,13781,12616,12657,11759,12926],#[11582,12172,13361,13602,13246,13738,12139,12357],#[10650,9919,12132,12299,11606,12003,10845,11864],#[11414,11228,12383,13001,11545,12455,12312,11658]]
private def invTab : Array (Array Nat) := #[#[753,645,656,62,738,701,911,337,0],#[146,169,682,134,401,249,294,403,0],#[836,847,68,642,348,894,700,834,0],#[319,209,628,802,378,582,274,572,0],#[301,161,390,594,954,31,346,621,0],#[870,829,586,830,121,710,248,231,0],#[234,709,330,220,910,739,965,924,0],#[122,830,348,352,926,734,725,235,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 6 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt6_actual2123 : linkedQ2018 * linkedAlt1920 6 = A := by
  ext i k
  exact alt_entry_of_pack2123 6 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt6_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 6).mulVec := by
  rw [linked_alt6_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt6_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 6)) 6 k = 0 := by
  rw [linked_alt6_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt6_actual2123
#print axioms linked_alt6_injective2123
#print axioms linked_alt6_annihilate2123
end RectangularH3.D8Arm1552
