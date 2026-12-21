import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[706,372,877,13,240,692,476,266],#[324,9,711,653,924,252,533,98],#[167,906,895,427,674,979,967,274],#[984,43,434,333,845,773,416,712],#[441,661,707,20,509,855,675,148],#[496,939,207,590,888,74,436,783],#[708,254,92,329,493,733,898,272],#[964,86,373,193,537,218,20,665],#[974,948,460,860,922,747,901,883]]
private def qTab : Array (Array Nat) := #[#[14724,13158,10066,10051,13989,11314,11113,13477],#[12717,12168,8838,10655,12823,9734,10062,13325],#[14701,13326,10684,12441,14287,13054,12461,14601],#[15471,13715,12865,12271,15335,12453,13796,15269],#[15190,14408,11300,11028,15570,11935,12892,15128],#[14714,12309,10559,9914,14161,12064,11676,13803],#[14428,11768,10615,10716,13640,11624,12423,13520],#[11400,10781,9999,9008,12562,9779,10735,12285],#[12746,11521,9341,10335,13028,11268,11019,14375]]
private def invTab : Array (Array Nat) := #[#[94,172,516,965,284,913,712,920,0],#[368,193,870,201,580,141,739,512,0],#[622,250,170,366,646,849,862,832,0],#[782,302,253,17,302,716,89,628,0],#[735,541,552,851,453,491,344,516,0],#[899,789,285,937,296,685,300,537,0],#[550,521,77,174,750,768,212,934,0],#[0,90,429,805,165,304,616,981,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 1 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt1_actual2123 : linkedQ2018 * linkedAlt1920 1 = A := by
  ext i k
  exact alt_entry_of_pack2123 1 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt1_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 1).mulVec := by
  rw [linked_alt1_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt1_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 1)) 1 k = 0 := by
  rw [linked_alt1_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt1_actual2123
#print axioms linked_alt1_injective2123
#print axioms linked_alt1_annihilate2123
end RectangularH3.D8Arm1552
