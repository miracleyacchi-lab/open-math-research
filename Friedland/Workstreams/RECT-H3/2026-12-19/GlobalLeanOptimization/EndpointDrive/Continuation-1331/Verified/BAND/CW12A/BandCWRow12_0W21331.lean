import BandCWGrid0W21312P1
import BandC12Join1331
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

private def c (i : Fin 34) : Nat := (#[90,579,121,738,588,43,411,207,889,583,811,620,463,1000,702,221,519,213,626,133,409,827,909,690,447,408,461,811,188,74,67,315,150,1] : Array Nat).getD i.val 0
private def r (j : Fin 2) : Nat := (#[128,89] : Array Nat).getD j.val 0
private def q (j : Fin 2) : Nat := (#[6672,6998] : Array Nat).getD j.val 0
private theorem hc (i : Fin 34) : win0CRead 12 i = (c i : ZMod 1009) :=
  c12_actual_words1331 i
private theorem hw (i : Fin 34) (j : Fin 2) :
    win0WSmall i (cwCol0W21312 j) = (cwW0W21312 i j : ZMod 1009) := by
  by_cases h : i.val < 17
  · have he : (⟨0+i.val, by omega⟩ : Fin 34) = i := Fin.ext (Nat.zero_add _)
    simpa only [he] using cwW_physical0W21312P0 ⟨i.val,h⟩ j
  · let k : Fin 17 := ⟨i.val-17,by omega⟩
    have he : (⟨17+k.val, by omega⟩ : Fin 34) = i := Fin.ext (by change 17+(i.val-17)=i.val; omega)
    simpa only [he] using cwW_physical0W21312P1 k j

private theorem hcheck :
    (∑ i : Fin 34, c i * pack (2^26) (List.ofFn (cwW0W21312 i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem cw_physical_12_0W21331 (j : Fin 2) :
    win0Physical win0K 12 (cwCol0W21312 j) = win0A 12 (cwCol0W21312 j) := by
  have hcB : ∀ i : Fin 34, c i < 1009 := by decide +kernel
  have hwB : ∀ i : Fin 34, ∀ k : Fin 2, cwW0W21312 i k < 1009 := by decide +kernel
  have hr : ∀ k, r k < 1009 := by decide +kernel
  have hq : ∀ k, r k + 1009 * q k < 2^26 := by decide +kernel
  have hs (k : Fin 2) : (∑ i : Fin 34, c i * cwW0W21312 i k) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 34, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcB i)) (Nat.le_of_lt (hwB i k))
      _ < _ := by simp
  rw [win0_physical_factor,Matrix.mul_apply]
  simp only [hc,hw]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
        c cwW0W21312 r q hs hr hq hcheck j
    _ = win0A 12 (cwCol0W21312 j) := by fin_cases j <;> rfl

#print axioms cw_physical_12_0W21331
end RectangularH3.LowDeficit.BAND
