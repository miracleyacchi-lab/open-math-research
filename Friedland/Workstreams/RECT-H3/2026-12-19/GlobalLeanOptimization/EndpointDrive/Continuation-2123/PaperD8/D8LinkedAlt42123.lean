import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[578,528,881,941,778,177,599,753],#[681,123,701,112,881,310,658,528],#[506,173,360,662,536,242,476,901],#[558,437,378,55,871,843,235,346],#[70,441,113,19,520,966,952,193],#[749,159,346,991,319,243,592,264],#[97,347,206,732,246,813,21,521],#[698,342,873,111,806,379,390,771],#[859,424,124,848,828,513,467,151]]
private def qTab : Array (Array Nat) := #[#[13391,10953,11436,10959,11359,11460,13749,10766],#[11885,10820,10692,10115,11453,9191,13671,9519],#[13811,13697,13596,11232,10695,13260,15254,11332],#[14524,14241,14456,13032,13692,13977,16454,12060],#[14363,13171,14209,13638,12559,13555,14931,11548],#[13423,11174,12296,10345,12589,11213,12764,10857],#[12630,11973,12091,11128,11586,11353,13355,10923],#[11731,10925,10903,8873,10870,11103,12373,8482],#[12485,10858,11195,9861,11244,9934,12324,9682]]
private def invTab : Array (Array Nat) := #[#[404,487,26,861,423,465,64,837,0],#[199,980,883,61,65,741,275,386,0],#[571,688,713,631,714,672,669,492,0],#[529,239,809,537,316,396,963,605,0],#[956,277,817,461,720,541,359,147,0],#[607,108,441,685,600,637,894,743,0],#[444,626,641,140,910,166,130,216,0],#[854,625,764,373,430,909,30,454,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 4 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt4_actual2123 : linkedQ2018 * linkedAlt1920 4 = A := by
  ext i k
  exact alt_entry_of_pack2123 4 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt4_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 4).mulVec := by
  rw [linked_alt4_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt4_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 4)) 4 k = 0 := by
  rw [linked_alt4_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt4_actual2123
#print axioms linked_alt4_injective2123
#print axioms linked_alt4_annihilate2123
end RectangularH3.D8Arm1552
