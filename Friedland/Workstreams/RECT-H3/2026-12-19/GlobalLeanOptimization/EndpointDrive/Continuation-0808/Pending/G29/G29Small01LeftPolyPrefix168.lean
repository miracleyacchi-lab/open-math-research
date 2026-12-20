import G29Small01LeftPolyPrefix136
import G29Temporal01LActual168Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at136 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+136) =
      digit (2^32) G29Temporal32At136_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 136 comparisons
are imported, not evaluated again. -/
theorem packed_prefix168_physical (k : ℕ) (hk : k < 168) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h136 : k < 136
  · exact packed_prefix136_physical k h136
  · have hlen : k-136 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at136 ⟨k-136,hlen⟩)
    have he := next_thirty_two_actual_joined_at136.2 (k-136) hlen
    change (digit (2^40) packedmoments (k-136+136) : ZMod 1009) =
      (digit (2^32) G29Temporal32At136_01L.momentsPacked (k-136) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 136 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix168_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
