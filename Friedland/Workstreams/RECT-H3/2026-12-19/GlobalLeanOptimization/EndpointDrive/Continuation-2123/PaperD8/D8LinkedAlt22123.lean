import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[625,719,92,414,790,682,40,128],#[562,517,516,738,73,453,573,702],#[983,867,528,1002,0,584,473,884],#[244,372,922,823,311,47,259,151],#[873,948,156,323,959,552,503,562],#[639,886,82,708,987,23,946,390],#[197,673,398,368,97,193,941,28],#[875,585,480,719,472,548,679,516],#[878,695,604,44,40,874,887,962]]
private def qTab : Array (Array Nat) := #[#[11088,11728,11974,10241,11349,13751,13441,9681],#[10143,11163,10997,10855,11372,13628,11754,10771],#[12641,12656,12009,12134,11990,15448,15909,12250],#[12085,13518,12960,13822,14219,16396,15768,12035],#[13012,13010,13370,12541,14894,14880,13839,11346],#[10703,11569,10473,11270,11860,14140,12844,10100],#[11139,12328,11617,10905,11343,15090,14027,11259],#[10281,11897,10817,10657,10295,13115,11707,8700],#[11808,11814,10841,11199,10999,11972,12810,9701]]
private def invTab : Array (Array Nat) := #[#[1000,1002,446,604,17,867,871,888,0],#[664,226,716,1008,88,154,940,856,0],#[735,246,91,45,361,830,437,626,0],#[11,181,425,981,369,946,154,620,0],#[196,196,861,167,36,553,456,438,0],#[511,824,430,827,713,384,722,553,0],#[122,176,997,313,0,815,971,25,0],#[309,648,635,38,42,501,718,700,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 2 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt2_actual2123 : linkedQ2018 * linkedAlt1920 2 = A := by
  ext i k
  exact alt_entry_of_pack2123 2 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt2_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 2).mulVec := by
  rw [linked_alt2_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt2_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 2)) 2 k = 0 := by
  rw [linked_alt2_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt2_actual2123
#print axioms linked_alt2_injective2123
#print axioms linked_alt2_annihilate2123
end RectangularH3.D8Arm1552
