import G29C1096Prefix
import G29C1128Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at1096 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+1096) =
      digit (2^32) G29Temporal32At1096_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 1096 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1128_physical (k : ℕ) (hk : k < 1128) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h1096 : k < 1096
  · exact packed_prefix1096_physical k h1096
  · have hlen : k-1096 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at1096 ⟨k-1096,hlen⟩)
    have he := next_thirty_two_actual_joined_at1096.2 (k-1096) hlen
    change (digit (2^40) packedmoments (k-1096+1096) : ZMod 1009) =
      (digit (2^32) G29Temporal32At1096_01L.momentsPacked (k-1096) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 1096 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1128_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
