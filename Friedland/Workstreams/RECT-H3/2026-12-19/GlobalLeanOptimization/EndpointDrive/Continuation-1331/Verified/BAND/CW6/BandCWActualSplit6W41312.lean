import BandCWGrid6W41312P1Lo
import BandCWGrid6W41312P1Hi
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

private def c (i : Fin 34) : Nat := (#[353,93,65,959,449,32,288,750,998,362,464,602,992,152,621,408,7,249,652,261,869,189,856,859,405,560,642,142,416,283,194,605,100,137] : Array Nat).getD i.val 0
private def r (j : Fin 4) : Nat := (#[859,174,150,285] : Array Nat).getD j.val 0
private def q (j : Fin 4) : Nat := (#[6384,5980,6033,6703] : Array Nat).getD j.val 0
private theorem hc (i : Fin 34) : win0CRead 9 i = (c i : ZMod 1009) :=
  win0_C9_actual_tape1248 i
private theorem hw (i : Fin 34) (j : Fin 4) :
    win0WSmall i (cwCol6W41312 j) = (cwW6W41312 i j : ZMod 1009) := by
  by_cases h : i.val < 17
  · have he : (⟨0+i.val, by omega⟩ : Fin 34) = i := Fin.ext (Nat.zero_add _)
    simpa only [he] using cwW_physical6W41312P0 ⟨i.val,h⟩ j
  · by_cases h2 : i.val < 25
    · let k : Fin 8 := ⟨i.val-17,by omega⟩
      have he : (⟨17+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 17+(i.val-17)=i.val; omega)
      simpa only [he] using cwW_physical6W41312P1Lo k j
    · let k : Fin 9 := ⟨i.val-25,by omega⟩
      have he : (⟨25+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 25+(i.val-25)=i.val; omega)
      simpa only [he] using cwW_physical6W41312P1Hi k j

private theorem hcheck :
    (∑ i : Fin 34, c i * pack (2^26) (List.ofFn (cwW6W41312 i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem cw_physical_9_6W41312 (j : Fin 4) :
    win0Physical win0K 9 (cwCol6W41312 j) = win0A 9 (cwCol6W41312 j) := by
  have hcB : ∀ i : Fin 34, c i < 1009 := by decide +kernel
  have hwB : ∀ i : Fin 34, ∀ k : Fin 4, cwW6W41312 i k < 1009 := by decide +kernel
  have hr : ∀ k, r k < 1009 := by decide +kernel
  have hq : ∀ k, r k + 1009 * q k < 2^26 := by decide +kernel
  have hs (k : Fin 4) : (∑ i : Fin 34, c i * cwW6W41312 i k) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 34, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcB i)) (Nat.le_of_lt (hwB i k))
      _ < _ := by simp
  rw [win0_physical_factor,Matrix.mul_apply]
  simp only [hc,hw]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
        c cwW6W41312 r q hs hr hq hcheck j
    _ = win0A 9 (cwCol6W41312 j) := by fin_cases j <;> rfl

#print axioms cw_physical_9_6W41312
end RectangularH3.LowDeficit.BAND
