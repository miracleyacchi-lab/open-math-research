import G29Small01LeftPolyPrefix328
import G29Temporal01LActual360Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at328 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+328) =
      digit (2^32) G29Temporal32At328_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 328 comparisons
are imported, not evaluated again. -/
theorem packed_prefix360_physical (k : ℕ) (hk : k < 360) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h328 : k < 328
  · exact packed_prefix328_physical k h328
  · have hlen : k-328 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at328 ⟨k-328,hlen⟩)
    have he := next_thirty_two_actual_joined_at328.2 (k-328) hlen
    change (digit (2^40) packedmoments (k-328+328) : ZMod 1009) =
      (digit (2^32) G29Temporal32At328_01L.momentsPacked (k-328) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 328 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix360_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
