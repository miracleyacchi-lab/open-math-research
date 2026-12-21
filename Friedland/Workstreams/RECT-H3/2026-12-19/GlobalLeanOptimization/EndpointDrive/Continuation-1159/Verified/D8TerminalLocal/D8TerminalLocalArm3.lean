import BandD8WindowMatrix1104
import D8TerminalLocalWords3
import BandD8TerminalRaw1142
import BandD8TerminalFactors1141

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139
open scoped Matrix BigOperators
private abbrev d8 := case3aD8Input1104
private abbrev mark436 : Fin d8.r := ⟨436,by decide⟩
private abbrev radix : ℕ := 2^32

private theorem weight_read (s : Fin 38) : (l3 s : F) = y436 s := by
  fin_cases s <;> rfl

private theorem res_read (k : U) : (r3 k : F) = selectedArm 3 k := by
  fin_cases k <;> rfl

theorem terminalArm3_local (k : U) :
    case3aD8C1104 pairBasis mark436 (readRow (3:J)) k = selectedArm 3 k := by
  have hc (s : Fin 38) := pairBasisWord_checked (3,s)
    (by rw [link3]; exact lit3_mask s)
  have hp (s : Fin 38) :
      pack radix (List.ofFn (pairBasisDigit (3,s))) = lit3 s :=
    (hc s).1.trans (link3 s)
  have hb (j : U) :
      (∑ s : Fin 38, l3 s * pairBasisDigit (3,s) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (l3_bound s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    l3 (fun s => pairBasisDigit (3,s)) r3 q3 hb r3_bound q3_bound
    (by simp only [hp]; exact lit3_pack) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow 3) = _
  rw [case3aD8Retained_apply1104, dif_pos (by decide : (readRow (3:J)).val < 12)]
  have hidx : (⟨(readRow (3:J)).val+1, by decide⟩ : Fin 13) = 3 := by decide
  simpa only [hidx, weight_read, res_read, y436_actual, pairBasis_entry] using hh

#print axioms terminalArm3_local
end RectangularH3.LowDeficit.BAND.D8Terminal
