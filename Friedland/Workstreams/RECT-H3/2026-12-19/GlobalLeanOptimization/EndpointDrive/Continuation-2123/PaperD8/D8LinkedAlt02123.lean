import D8LinkedAltBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def rTab : Array (Array Nat) := #[#[691,675,25,566,57,420,543,825],#[762,480,45,181,316,328,430,515],#[233,310,218,273,626,344,854,373],#[361,862,87,358,759,29,719,536],#[573,92,664,872,834,428,479,129],#[164,820,110,107,848,567,742,988],#[913,790,180,103,723,869,229,116],#[438,990,111,101,439,532,131,150],#[65,1000,666,112,508,151,298,12]]
private def qTab : Array (Array Nat) := #[#[12136,14325,11252,11020,12226,12091,13201,12313],#[12554,10992,11279,11634,11429,11074,12633,11930],#[14161,14879,13996,12997,13073,13685,14436,13003],#[14907,14272,13859,13600,14534,14521,14986,15043],#[12294,14054,13699,12818,14528,13629,14813,14296],#[12592,11743,11999,11224,11881,12000,12505,12127],#[12169,13062,13356,11061,12278,12193,13577,12234],#[12028,10885,10184,11030,10547,11578,11141,11388],#[11891,12288,11639,10407,12510,10578,11658,12467]]
private def invTab : Array (Array Nat) := #[#[644,957,150,743,80,679,426,402,0],#[590,633,331,38,746,53,753,512,0],#[719,52,652,418,774,542,412,891,0],#[904,231,682,914,414,704,40,171,0],#[620,146,263,939,206,148,665,900,0],#[800,361,830,651,419,603,171,224,0],#[912,512,953,352,647,689,570,234,0],#[370,251,675,432,573,581,985,531,0]]
private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 0 j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt0_actual2123 : linkedQ2018 * linkedAlt1920 0 = A := by
  ext i k
  exact alt_entry_of_pack2123 0 i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt0_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 0).mulVec := by
  rw [linked_alt0_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt0_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 0)) 0 k = 0 := by
  rw [linked_alt0_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt0_actual2123
#print axioms linked_alt0_injective2123
#print axioms linked_alt0_annihilate2123
end RectangularH3.D8Arm1552
