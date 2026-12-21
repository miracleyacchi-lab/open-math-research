import G29C1032Prefix
import G29C1064Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at1032 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+1032) =
      digit (2^32) G29Temporal32At1032_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 1032 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1064_physical (k : ℕ) (hk : k < 1064) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h1032 : k < 1032
  · exact packed_prefix1032_physical k h1032
  · have hlen : k-1032 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at1032 ⟨k-1032,hlen⟩)
    have he := next_thirty_two_actual_joined_at1032.2 (k-1032) hlen
    change (digit (2^40) packedmoments (k-1032+1032) : ZMod 1009) =
      (digit (2^32) G29Temporal32At1032_01L.momentsPacked (k-1032) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 1032 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1064_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
