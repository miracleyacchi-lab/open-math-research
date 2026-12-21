import G29Small01LeftPolyPrefix904
import G29C936Actual

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at904 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+904) =
      digit (2^32) G29Temporal32At904_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 904 comparisons
are imported, not evaluated again. -/
theorem packed_prefix936_physical (k : ℕ) (hk : k < 936) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h904 : k < 904
  · exact packed_prefix904_physical k h904
  · have hlen : k-904 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at904 ⟨k-904,hlen⟩)
    have he := next_thirty_two_actual_joined_at904.2 (k-904) hlen
    change (digit (2^40) packedmoments (k-904+904) : ZMod 1009) =
      (digit (2^32) G29Temporal32At904_01L.momentsPacked (k-904) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 904 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix936_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
