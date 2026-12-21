import G29Small01LeftPolyPrefix712
import G29Temporal01LActual744Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at712 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+712) =
      digit (2^32) G29Temporal32At712_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 712 comparisons
are imported, not evaluated again. -/
theorem packed_prefix744_physical (k : ℕ) (hk : k < 744) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h712 : k < 712
  · exact packed_prefix712_physical k h712
  · have hlen : k-712 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at712 ⟨k-712,hlen⟩)
    have he := next_thirty_two_actual_joined_at712.2 (k-712) hlen
    change (digit (2^40) packedmoments (k-712+712) : ZMod 1009) =
      (digit (2^32) G29Temporal32At712_01L.momentsPacked (k-712) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 712 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix744_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
