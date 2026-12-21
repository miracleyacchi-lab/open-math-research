import G29Small01LeftPolyPrefix360
import G29Temporal01LActual392Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at360 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+360) =
      digit (2^32) G29Temporal32At360_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 360 comparisons
are imported, not evaluated again. -/
theorem packed_prefix392_physical (k : ℕ) (hk : k < 392) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h360 : k < 360
  · exact packed_prefix360_physical k h360
  · have hlen : k-360 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at360 ⟨k-360,hlen⟩)
    have he := next_thirty_two_actual_joined_at360.2 (k-360) hlen
    change (digit (2^40) packedmoments (k-360+360) : ZMod 1009) =
      (digit (2^32) G29Temporal32At360_01L.momentsPacked (k-360) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 360 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix392_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
