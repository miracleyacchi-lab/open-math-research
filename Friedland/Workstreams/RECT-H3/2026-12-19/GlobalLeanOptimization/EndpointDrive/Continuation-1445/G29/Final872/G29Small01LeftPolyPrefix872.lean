import G29Small01LeftPolyPrefix840
import G29Temporal01LActual872Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at840 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+840) =
      digit (2^32) G29Temporal32At840_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 840 comparisons
are imported, not evaluated again. -/
theorem packed_prefix872_physical (k : ℕ) (hk : k < 872) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h840 : k < 840
  · exact packed_prefix840_physical k h840
  · have hlen : k-840 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at840 ⟨k-840,hlen⟩)
    have he := next_thirty_two_actual_joined_at840.2 (k-840) hlen
    change (digit (2^40) packedmoments (k-840+840) : ZMod 1009) =
      (digit (2^32) G29Temporal32At840_01L.momentsPacked (k-840) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 840 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix872_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
