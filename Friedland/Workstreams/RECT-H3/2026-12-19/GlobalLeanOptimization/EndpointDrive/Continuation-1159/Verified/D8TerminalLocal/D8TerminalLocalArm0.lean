import BandD8WindowMatrix1104
import D8TerminalLocalCheck0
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

private theorem weight_read (s : Fin 13) : (l0 s : F) = x436 s := by
  fin_cases s <;> rfl

private theorem res_read (k : U) : (r0 k : F) = selectedArm 0 k := by
  fin_cases k <;> rfl

theorem terminalArm0_local (k : U) :
    case3aD8C1104 pairBasis mark436 (readRow (0:J)) k = selectedArm 0 k := by
  have hc (s : Fin 13) := pairBasisWord_checked (s,37)
    (by rw [link0]; exact lit0_mask s)
  have hp (s : Fin 13) :
      pack radix (List.ofFn (pairBasisDigit (s,37))) = lit0 s :=
    (hc s).1.trans (link0 s)
  have hb (j : U) :
      (∑ s : Fin 13, l0 s * pairBasisDigit (s,37) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 13, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (l0_bound s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 13*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    l0 (fun s => pairBasisDigit (s,37)) r0 q0 hb r0_bound q0_bound
    (by simp only [hp]; exact lit0_pack) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow 0) = _
  rw [case3aD8Retained_apply1104, dif_neg (by decide : ¬ (readRow (0:J)).val < 12)]
  have hidx : (⟨(readRow (0:J)).val-11, by decide⟩ : Fin 38) = 37 := by decide
  simpa only [hidx, weight_read, res_read, x436_actual, pairBasis_entry] using hh

#print axioms terminalArm0_local
end RectangularH3.LowDeficit.BAND.D8Terminal
