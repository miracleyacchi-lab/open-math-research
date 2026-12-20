import G29Small01LeftPolyPrefix40
import G29Temporal01LActual72Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at40 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+40) =
      digit (2^32) G29Temporal32At40_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first forty comparisons
are imported, not evaluated again. -/
theorem packed_prefix72_physical (k : ℕ) (hk : k < 72) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h40 : k < 40
  · exact packed_prefix40_physical k h40
  · have hlen : k-40 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at40 ⟨k-40,hlen⟩)
    have he := next_thirty_two_actual_joined_at40.2 (k-40) hlen
    change (digit (2^40) packedmoments (k-40+40) : ZMod 1009) =
      (digit (2^32) G29Temporal32At40_01L.momentsPacked (k-40) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 40 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix72_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
