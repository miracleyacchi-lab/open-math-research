import G29Small01LeftPolyPrefix200
import G29Temporal01LActual232Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at200 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+200) =
      digit (2^32) G29Temporal32At200_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 200 comparisons
are imported, not evaluated again. -/
theorem packed_prefix232_physical (k : ℕ) (hk : k < 232) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h200 : k < 200
  · exact packed_prefix200_physical k h200
  · have hlen : k-200 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at200 ⟨k-200,hlen⟩)
    have he := next_thirty_two_actual_joined_at200.2 (k-200) hlen
    change (digit (2^40) packedmoments (k-200+200) : ZMod 1009) =
      (digit (2^32) G29Temporal32At200_01L.momentsPacked (k-200) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 200 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix232_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
