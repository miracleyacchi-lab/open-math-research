import G29RowTile0A1050B1012M4N16Numeric
import G29RowTile0A35B92M4N16Numeric
import G29PackedRowTile
namespace RectangularH3.External.G29.Multi0A1050B92M4N16
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

abbrev ltape := RectangularH3.External.G29.Multi0A1050B1012M4N16.ltape
abbrev utape := RectangularH3.External.G29.Multi0A35B92M4N16.utape
def digit (v i : Nat) := (v >>> (10*i)) % 1024
def l (i : Fin 4) (t : Fin 108) := digit (ltape i) t.val
def u (t : Fin 108) (j : Fin 16) := digit (utape j) t.val
def sx (i : Fin 4) : Nat := (#[826,567,809,301] : Array Nat)[i.val]!
def sy (i : Fin 4) (j : Fin 16) : Nat := (#[#[532,450,559,473,741,137,61,209,637,641,918,538,927,237,257,752],#[532,450,559,473,741,137,61,209,637,641,918,538,927,237,257,752],#[430,191,768,938,40,558,130,993,683,672,896,194,784,897,845,354],#[969,621,1001,865,117,971,796,117,437,715,395,471,262,353,732,627]] : Array (Array Nat))[i.val]![j.val]!
def c (i : Fin 4) (j : Fin 16) : Nat := (#[#[24046,23195,21165,23761,23666,25321,25905,24447,25909,27859,27018,25525,27464,24664,26270,27599],#[27035,25446,23903,24833,27259,27234,28563,25126,27649,29312,29026,27626,27351,24138,28471,30822],#[24334,26086,24691,27304,28280,28879,28832,24398,28795,30282,29360,28329,29099,25013,27356,30320],#[25643,25147,21828,24340,25644,26474,26517,22353,26347,28314,29024,26380,29244,23150,25178,28802]] : Array (Array Nat))[i.val]![j.val]!
def pair (i : Fin 4) : Nat × Nat := (#[(246,239),(247,239),(239,247),(248,249)] : Array (Nat × Nat))[i.val]!
def ri (i : Fin 4) : Fin 1103 := ⟨1050+i.val,by omega⟩
def cj (j : Fin 16) : Fin 1103 := ⟨92+j.val,by omega⟩
theorem usmall : ∀ j, utape j<2^(10*108) := by decide +kernel
private theorem fit : ∀ i j, sx i*sy i j+1009*c i j < 2^31 := by decide +kernel
theorem bounds (i : Fin 4) (j : Fin 16) :
    (∑ t, l i t*u t j)+1009*1008 < 2^31 ∧ sx i*sy i j+1009*c i j < 2^31 := by
  refine ⟨?_, fit i j⟩
  have h : (∑ t, l i t*u t j) ≤ ∑ _ : Fin 108, 1023*1023 := by
    apply Finset.sum_le_sum
    intro t _
    have hL : l i t < 1024 := Nat.mod_lt _ (by decide)
    have hU : u t j < 1024 := Nat.mod_lt _ (by decide)
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) (by decide)
theorem exactPack :
    (∑ t, pack ((2^31:Nat)^16) (List.ofFn fun i => l i t) * pack (2^31) (List.ofFn (u t))) +
      1009*packRows (2^31) (fun _ : Fin 4 => fun _ : Fin 16 => 1008) =
    pack ((2^31:Nat)^16) (List.ofFn fun i => sx i * pack (2^31) (List.ofFn (sy i))) +
      1009*packRows (2^31) c := by decide +kernel
#print axioms exactPack
#print axioms bounds
#print axioms usmall
end
end RectangularH3.External.G29.Multi0A1050B92M4N16
