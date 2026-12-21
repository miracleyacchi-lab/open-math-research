import BandD8WindowMatrix1104
import D8TerminalLocalWords6
import BandD8FastMark1139
import BandD8TerminalRaw1142
import BandD8TerminalFactors1141

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139
open scoped Matrix BigOperators
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev d8 := case3aD8Input1104
private abbrev mark375 : Fin d8.r := ⟨375,by decide⟩
private abbrev radix : ℕ := 2^32

def weight375_1248 (j : Fin 38) : Nat := (#[1,233,72,773,72,563,10,496,672,562,862,419,684,890,18,588,419,526,792,261,816,107,810,850,625,369,214,159,608,710,86,843,876,669,372,746,516,949] : Array Nat)[j.val]!
def row375_1248 (j : Fin 57) : Nat := (#[581,359,34,70,219,634,123,752,420,126,361,420,517,66,741,467,877,723,866,452,78,890,103,928,739,906,150,676,254,175,298,823,894,710,501,302,791,337,499,426,951,189,262,591,777,492,422,531,682,456,195,73,557,622,177,803,553] : Array Nat)[j.val]!
def carry375_1248 (j : Fin 57) : Nat := (#[10122,8982,9595,9886,8253,8499,11045,10794,10935,7626,10403,9327,11257,9115,10439,9282,8241,10859,9782,8970,9338,10038,9260,9093,7693,9640,9236,11506,10294,8581,9857,10865,9941,7853,8456,9005,10450,10552,9016,8754,8908,9727,8071,8966,9514,8142,9999,8690,8988,9305,10590,9213,9633,9069,11041,10000,9623] : Array Nat)[j.val]!

private theorem boundsWeight (s : Fin 38) : weight375_1248 s < 1009 := by
  fin_cases s <;> decide +kernel
private theorem boundsRow (s : U) : row375_1248 s < 1009 := by
  fin_cases s <;> decide +kernel
private theorem boundsCarry (s : U) : row375_1248 s + 1009*carry375_1248 s < radix := by
  fin_cases s <;> decide +kernel
private theorem weight_read375 (s : Fin 38) :
    (weight375_1248 s : F) = d8.coordY mark375 s := by
  rw [case3aD8_coordY_fast1139]
  fin_cases s <;> decide +kernel

private theorem packed375 :
    (∑ s : Fin 38, weight375_1248 s * lit6 s) =
      pack radix (List.ofFn row375_1248) + 1009 * pack radix (List.ofFn carry375_1248) := by
  decide +kernel

theorem firstWindow_physical_C_row5_1248 (k : U) :
    case3aD8C1104 pairBasis mark375 (5 : Fin 49) k = (row375_1248 k : F) := by
  have hc (s : Fin 38) := pairBasisWord_checked (6,s)
    (by rw [link6]; exact lit6_mask s)
  have hp (s : Fin 38) :
      pack radix (List.ofFn (pairBasisDigit (6,s))) = lit6 s :=
    (hc s).1.trans (link6 s)
  have hb (j : U) : (∑ s : Fin 38, weight375_1248 s * pairBasisDigit (6,s) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (boundsWeight s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    weight375_1248 (fun s => pairBasisDigit (6,s)) row375_1248 carry375_1248
    hb boundsRow boundsCarry (by simp only [hp]; exact packed375) k
  change (case3aD8Retained1104 mark375).mulVec (fun q => pairBasis q k) (5 : Fin 49) = _
  rw [case3aD8Retained_apply1104, dif_pos (by decide : (5:Fin 49).val < 12)]
  have hidx : (⟨(5:Fin 49).val+1, by decide⟩ : Fin 13) = 6 := by decide
  simpa only [hidx, weight_read375, pairBasis_entry] using hh

#print axioms firstWindow_physical_C_row5_1248
end RectangularH3.LowDeficit.BAND.D8Terminal
