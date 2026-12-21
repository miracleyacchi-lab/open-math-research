import G29C968Prefix
import G29C1000Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at968 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+968) =
      digit (2^32) G29Temporal32At968_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 968 comparisons
are imported, not evaluated again. -/
theorem packed_prefix1000_physical (k : ℕ) (hk : k < 1000) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h968 : k < 968
  · exact packed_prefix968_physical k h968
  · have hlen : k-968 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at968 ⟨k-968,hlen⟩)
    have he := next_thirty_two_actual_joined_at968.2 (k-968) hlen
    change (digit (2^40) packedmoments (k-968+968) : ZMod 1009) =
      (digit (2^32) G29Temporal32At968_01L.momentsPacked (k-968) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 968 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix1000_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
