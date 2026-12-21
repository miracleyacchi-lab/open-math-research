import G29Small01LeftPolyPrefix744
import G29Temporal01LActual776Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at744 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+744) =
      digit (2^32) G29Temporal32At744_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 744 comparisons
are imported, not evaluated again. -/
theorem packed_prefix776_physical (k : ℕ) (hk : k < 776) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h744 : k < 744
  · exact packed_prefix744_physical k h744
  · have hlen : k-744 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at744 ⟨k-744,hlen⟩)
    have he := next_thirty_two_actual_joined_at744.2 (k-744) hlen
    change (digit (2^40) packedmoments (k-744+744) : ZMod 1009) =
      (digit (2^32) G29Temporal32At744_01L.momentsPacked (k-744) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 744 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix776_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
