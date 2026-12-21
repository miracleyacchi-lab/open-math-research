import BandCWGrid2W41312P1Lo
import BandCWGrid2W41312P1Hi
import BandC12Join1331
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

private def c (i : Fin 34) : Nat := (#[90,579,121,738,588,43,411,207,889,583,811,620,463,1000,702,221,519,213,626,133,409,827,909,690,447,408,461,811,188,74,67,315,150,1] : Array Nat).getD i.val 0
private def r (j : Fin 4) : Nat := (#[982,421,415,286] : Array Nat).getD j.val 0
private def q (j : Fin 4) : Nat := (#[8104,5889,5796,5893] : Array Nat).getD j.val 0
private theorem hc (i : Fin 34) : win0CRead 12 i = (c i : ZMod 1009) :=
  c12_actual_words1331 i
private theorem hw (i : Fin 34) (j : Fin 4) :
    win0WSmall i (cwCol2W41312 j) = (cwW2W41312 i j : ZMod 1009) := by
  by_cases h : i.val < 17
  · have he : (⟨0+i.val, by omega⟩ : Fin 34) = i := Fin.ext (Nat.zero_add _)
    simpa only [he] using cwW_physical2W41312P0 ⟨i.val,h⟩ j
  · by_cases h2 : i.val < 25
    · let k : Fin 8 := ⟨i.val-17,by omega⟩
      have he : (⟨17+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 17+(i.val-17)=i.val; omega)
      simpa only [he] using cwW_physical2W41312P1Lo k j
    · let k : Fin 9 := ⟨i.val-25,by omega⟩
      have he : (⟨25+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 25+(i.val-25)=i.val; omega)
      simpa only [he] using cwW_physical2W41312P1Hi k j

private theorem hcheck :
    (∑ i : Fin 34, c i * pack (2^26) (List.ofFn (cwW2W41312 i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem cw_physical_12_2W41331 (j : Fin 4) :
    win0Physical win0K 12 (cwCol2W41312 j) = win0A 12 (cwCol2W41312 j) := by
  have hcB : ∀ i : Fin 34, c i < 1009 := by decide +kernel
  have hwB : ∀ i : Fin 34, ∀ k : Fin 4, cwW2W41312 i k < 1009 := by decide +kernel
  have hr : ∀ k, r k < 1009 := by decide +kernel
  have hq : ∀ k, r k + 1009 * q k < 2^26 := by decide +kernel
  have hs (k : Fin 4) : (∑ i : Fin 34, c i * cwW2W41312 i k) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 34, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcB i)) (Nat.le_of_lt (hwB i k))
      _ < _ := by simp
  rw [win0_physical_factor,Matrix.mul_apply]
  simp only [hc,hw]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
        c cwW2W41312 r q hs hr hq hcheck j
    _ = win0A 12 (cwCol2W41312 j) := by fin_cases j <;> rfl

#print axioms cw_physical_12_2W41331
end RectangularH3.LowDeficit.BAND
