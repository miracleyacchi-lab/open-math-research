import G29Small01LeftPolyPrefix872
import G29Temporal01LActual904Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at872 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+872) =
      digit (2^32) G29Temporal32At872_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 872 comparisons
are imported, not evaluated again. -/
theorem packed_prefix904_physical (k : ℕ) (hk : k < 904) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h872 : k < 872
  · exact packed_prefix872_physical k h872
  · have hlen : k-872 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at872 ⟨k-872,hlen⟩)
    have he := next_thirty_two_actual_joined_at872.2 (k-872) hlen
    change (digit (2^40) packedmoments (k-872+872) : ZMod 1009) =
      (digit (2^32) G29Temporal32At872_01L.momentsPacked (k-872) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 872 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix904_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
