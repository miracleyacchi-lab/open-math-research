import G29C1192Prefix
import G29C1224Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at1192 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+1192) =
      digit (2^32) G29Temporal32At1192_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 1192 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1224_physical (k : ℕ) (hk : k < 1224) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h1192 : k < 1192
  · exact packed_prefix1192_physical k h1192
  · have hlen : k-1192 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at1192 ⟨k-1192,hlen⟩)
    have he := next_thirty_two_actual_joined_at1192.2 (k-1192) hlen
    change (digit (2^40) packedmoments (k-1192+1192) : ZMod 1009) =
      (digit (2^32) G29Temporal32At1192_01L.momentsPacked (k-1192) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 1192 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1224_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
