import D8W0Check1312
import D8W0Raw1312
import D8TerminalLocalWords1
import BandD8WindowMatrix1104

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139
open scoped Matrix BigOperators
set_option maxRecDepth 30000
private abbrev radix : ℕ := 2^32
private abbrev mark : Fin case3aD8Input1104.r := ⟨375,by decide⟩

private theorem weight_read_w0 (s : Fin 38) : (lW0 s : ZMod 1009) = y375 s := by
  fin_cases s <;> rfl

theorem physical_w0_c375_row0_1312 (k : Fin 57) :
    case3aD8C1104 pairBasis mark 0 k = (rW0 k : ZMod 1009) := by
  have hc (s : Fin 38) := pairBasisWord_checked (1,s)
    (by rw [link1]; exact lit1_mask s)
  have hp (s : Fin 38) :
      pack radix (List.ofFn (pairBasisDigit (1,s))) = lit1 s :=
    (hc s).1.trans (link1 s)
  have hb (j : Fin 57) :
      (∑ s : Fin 38, lW0 s * pairBasisDigit (1,s) j) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (lW0_bound s)) (Nat.le_of_lt ((hc s).2 j))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  have hh := zmod_matmul_of_exact_packed_rows1312 (B:=radix) (p:=1009) (by decide)
    (I:=Unit) (fun _ => lW0) (fun s => pairBasisDigit (1,s))
    (fun _ => rW0) (fun _ => qW0) lit1 hp
    (fun _ => hb) (fun _ => rW0_bound) (fun _ => qW0_bound)
    (fun _ => litW0_pack) () k
  change (case3aD8Retained1104 mark).mulVec (fun q => pairBasis q k) (0:Fin 49) = _
  rw [case3aD8Retained_apply1104, dif_pos (by decide : (0:Fin 49).val < 12)]
  have hidx : (⟨(0:Fin 49).val+1, by decide⟩ : Fin 13) = 1 := by decide
  simpa only [hidx,weight_read_w0,y375_actual,pairBasis_entry] using hh

#print axioms physical_w0_c375_row0_1312
end RectangularH3.LowDeficit.BAND.D8Terminal
