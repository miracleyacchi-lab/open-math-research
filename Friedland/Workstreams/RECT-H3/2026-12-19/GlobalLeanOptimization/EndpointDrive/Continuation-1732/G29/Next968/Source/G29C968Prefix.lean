import G29C936Prefix
import G29C968Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at936 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+936) =
      digit (2^32) G29Temporal32At936_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 936 comparisons
are imported, not evaluated again. -/
theorem packed_prefix968_physical (k : ℕ) (hk : k < 968) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h936 : k < 936
  · exact packed_prefix936_physical k h936
  · have hlen : k-936 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at936 ⟨k-936,hlen⟩)
    have he := next_thirty_two_actual_joined_at936.2 (k-936) hlen
    change (digit (2^40) packedmoments (k-936+936) : ZMod 1009) =
      (digit (2^32) G29Temporal32At936_01L.momentsPacked (k-936) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 936 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix968_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
