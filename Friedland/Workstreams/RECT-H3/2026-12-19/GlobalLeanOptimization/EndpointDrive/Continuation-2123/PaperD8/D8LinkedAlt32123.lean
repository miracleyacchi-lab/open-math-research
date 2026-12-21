import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[661,868,465,539,170,452,304,675],#[923,6,698,230,979,237,829,749],#[421,438,755,652,76,232,631,114],#[632,299,816,225,118,420,696,790],#[804,931,283,164,501,327,962,77],#[871,302,151,78,20,6,182,515],#[117,528,358,397,553,352,1,867],#[649,131,679,698,474,743,240,412],#[278,755,312,86,517,192,604,587]]
private def qTab : Array (Array Nat) := #[#[12445,12512,12590,12212,13327,9629,12327,12115],#[12426,12472,10396,11770,11808,10113,11521,10426],#[14024,13757,11755,12851,13586,11506,13589,11729],#[14696,15018,14720,13815,14882,12350,14156,13414],#[12762,13917,13036,13275,14527,11745,13623,13322],#[11934,13205,11040,11656,12487,9950,12360,11809],#[12459,12927,11673,12015,12703,10652,12119,12730],#[11735,11620,10830,12486,12232,10152,10675,10431],#[12882,12045,11458,12479,12953,10713,11438,11246]]
private def invTab : Array (Array Nat) := #[#[382,237,803,735,961,999,624,950,0],#[502,797,704,780,908,710,14,239,0],#[99,971,940,819,87,903,771,349,0],#[723,740,744,773,183,991,117,939,0],#[214,577,300,41,994,903,537,498,0],#[876,89,831,545,67,417,184,799,0],#[717,537,145,799,941,130,405,479,0],#[385,50,229,295,352,918,186,630,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 3 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt3_actual2123 : linkedQ2018 * linkedAlt1920 3 = A := by
  ext i k
  exact alt_entry_of_pack2123 3 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt3_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 3).mulVec := by
  rw [linked_alt3_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt3_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 3)) 3 k = 0 := by
  rw [linked_alt3_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt3_actual2123
#print axioms linked_alt3_injective2123
#print axioms linked_alt3_annihilate2123
end RectangularH3.D8Arm1552
