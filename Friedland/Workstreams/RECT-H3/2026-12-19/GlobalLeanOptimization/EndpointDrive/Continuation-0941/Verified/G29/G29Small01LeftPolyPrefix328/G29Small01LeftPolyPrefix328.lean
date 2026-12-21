import G29Small01LeftPolyPrefix296
import G29Temporal01LActual328Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at296 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+296) =
      digit (2^32) G29Temporal32At296_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 296 comparisons
are imported, not evaluated again. -/
theorem packed_prefix328_physical (k : ℕ) (hk : k < 328) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h296 : k < 296
  · exact packed_prefix296_physical k h296
  · have hlen : k-296 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at296 ⟨k-296,hlen⟩)
    have he := next_thirty_two_actual_joined_at296.2 (k-296) hlen
    change (digit (2^40) packedmoments (k-296+296) : ZMod 1009) =
      (digit (2^32) G29Temporal32At296_01L.momentsPacked (k-296) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 296 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix328_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
