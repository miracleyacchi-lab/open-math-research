import G29Small01LeftPolyPrefix488
import G29Temporal01LActual520Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at488 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+488) =
      digit (2^32) G29Temporal32At488_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 488 comparisons
are imported, not evaluated again. -/
theorem packed_prefix520_physical (k : ℕ) (hk : k < 520) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h488 : k < 488
  · exact packed_prefix488_physical k h488
  · have hlen : k-488 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at488 ⟨k-488,hlen⟩)
    have he := next_thirty_two_actual_joined_at488.2 (k-488) hlen
    change (digit (2^40) packedmoments (k-488+488) : ZMod 1009) =
      (digit (2^32) G29Temporal32At488_01L.momentsPacked (k-488) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 488 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix520_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
