import G29C1160Prefix
import G29C1192Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at1160 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+1160) =
      digit (2^32) G29Temporal32At1160_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 1160 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1192_physical (k : ℕ) (hk : k < 1192) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h1160 : k < 1160
  · exact packed_prefix1160_physical k h1160
  · have hlen : k-1160 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at1160 ⟨k-1160,hlen⟩)
    have he := next_thirty_two_actual_joined_at1160.2 (k-1160) hlen
    change (digit (2^40) packedmoments (k-1160+1160) : ZMod 1009) =
      (digit (2^32) G29Temporal32At1160_01L.momentsPacked (k-1160) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 1160 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1192_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
