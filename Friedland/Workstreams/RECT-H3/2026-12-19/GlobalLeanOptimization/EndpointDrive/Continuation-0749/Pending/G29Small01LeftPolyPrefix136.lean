import G29Small01LeftPolyPrefix104
import G29Temporal01LActual136Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at104 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+104) =
      digit (2^32) G29Temporal32At104_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 104 comparisons
are imported, not evaluated again. -/
theorem packed_prefix136_physical (k : ℕ) (hk : k < 136) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h104 : k < 104
  · exact packed_prefix104_physical k h104
  · have hlen : k-104 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at104 ⟨k-104,hlen⟩)
    have he := next_thirty_two_actual_joined_at104.2 (k-104) hlen
    change (digit (2^40) packedmoments (k-104+104) : ZMod 1009) =
      (digit (2^32) G29Temporal32At104_01L.momentsPacked (k-104) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 104 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix136_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
