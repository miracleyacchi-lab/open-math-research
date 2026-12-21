import G29C1128Prefix
import G29C1160Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at1128 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+1128) =
      digit (2^32) G29Temporal32At1128_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 1128 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1160_physical (k : ℕ) (hk : k < 1160) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h1128 : k < 1128
  · exact packed_prefix1128_physical k h1128
  · have hlen : k-1128 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at1128 ⟨k-1128,hlen⟩)
    have he := next_thirty_two_actual_joined_at1128.2 (k-1128) hlen
    change (digit (2^40) packedmoments (k-1128+1128) : ZMod 1009) =
      (digit (2^32) G29Temporal32At1128_01L.momentsPacked (k-1128) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 1128 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1160_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
