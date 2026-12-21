import BandD8WindowMatrix1104
import D8TerminalLocalWords4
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

private theorem weight_read (s : Fin 38) : (l4 s : F) = y436 s := by
  fin_cases s <;> rfl

private theorem res_read (k : U) : (r4 k : F) = selectedArm 4 k := by
  fin_cases k <;> rfl

theorem terminalArm4_local (k : U) :
    case3aD8C1104 pairBasis mark436 (readRow (4:J)) k = selectedArm 4 k := by
  have hc (s : Fin 38) := pairBasisWord_checked (4,s)
    (by rw [link4]; exact lit4_mask s)
  have hp (s : Fin 38) :
      pack radix (List.ofFn (pairBasisDigit (4,s))) = lit4 s :=
    (hc s).1.trans (link4 s)
  have hb (j : U) :
      (∑ s : Fin 38, l4 s * pairBasisDigit (4,s) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (l4_bound s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    l4 (fun s => pairBasisDigit (4,s)) r4 q4 hb r4_bound q4_bound
    (by simp only [hp]; exact lit4_pack) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow 4) = _
  rw [case3aD8Retained_apply1104, dif_pos (by decide : (readRow (4:J)).val < 12)]
  have hidx : (⟨(readRow (4:J)).val+1, by decide⟩ : Fin 13) = 4 := by decide
  simpa only [hidx, weight_read, res_read, y436_actual, pairBasis_entry] using hh

#print axioms terminalArm4_local
end RectangularH3.LowDeficit.BAND.D8Terminal
