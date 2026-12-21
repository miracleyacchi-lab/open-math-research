import BandD8WindowMatrix1104
import D8TerminalLocalWords9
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

private theorem weight_read (s : Fin 38) : (l9 s : F) = y436 s := by
  fin_cases s <;> rfl

private theorem res_read (k : U) : (r9 k : F) = selectedArm 9 k := by
  fin_cases k <;> rfl

theorem terminalArm9_local (k : U) :
    case3aD8C1104 pairBasis mark436 (readRow (9:J)) k = selectedArm 9 k := by
  have hc (s : Fin 38) := pairBasisWord_checked (9,s)
    (by rw [link9]; exact lit9_mask s)
  have hp (s : Fin 38) :
      pack radix (List.ofFn (pairBasisDigit (9,s))) = lit9 s :=
    (hc s).1.trans (link9 s)
  have hb (j : U) :
      (∑ s : Fin 38, l9 s * pairBasisDigit (9,s) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (l9_bound s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    l9 (fun s => pairBasisDigit (9,s)) r9 q9 hb r9_bound q9_bound
    (by simp only [hp]; exact lit9_pack) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow 9) = _
  rw [case3aD8Retained_apply1104, dif_pos (by decide : (readRow (9:J)).val < 12)]
  have hidx : (⟨(readRow (9:J)).val+1, by decide⟩ : Fin 13) = 9 := by decide
  simpa only [hidx, weight_read, res_read, y436_actual, pairBasis_entry] using hh

#print axioms terminalArm9_local
end RectangularH3.LowDeficit.BAND.D8Terminal
