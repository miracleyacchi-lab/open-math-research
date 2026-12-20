import G29Small01LeftPolyPrefix168
import G29Temporal01LActual200Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at168 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+168) =
      digit (2^32) G29Temporal32At168_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 168 comparisons
are imported, not evaluated again. -/
theorem packed_prefix200_physical (k : ℕ) (hk : k < 200) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h168 : k < 168
  · exact packed_prefix168_physical k h168
  · have hlen : k-168 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at168 ⟨k-168,hlen⟩)
    have he := next_thirty_two_actual_joined_at168.2 (k-168) hlen
    change (digit (2^40) packedmoments (k-168+168) : ZMod 1009) =
      (digit (2^32) G29Temporal32At168_01L.momentsPacked (k-168) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 168 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix200_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
