import ThirdG8GuardedRawProjection2342
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

namespace RectangularH3.ThirdG9
open scoped BigOperators

/-- Literal ordinary and normalized-bridge equation accounting.
The bridge-free case uses N+d tests. One normalized bridge first
removes one radial and one ordinary-cross slot, then restores exactly
min(r-1,2) additional codimension. The signed inequality is strict
because the projective form loses its common scalar coordinate. -/
theorem g9_signed_actual_budget0005 (A B r N D : ℕ) (loss codim : ℚ) (bridged : Bool)
    (hr : 0 < r) (hR₀ : r ≤ A) (hR₁ : r ≤ B) (hDim : N+D=A*B)
    (hLoss : loss + (if bridged then (2:ℚ)-min (r-1 : ℚ) 2 else 0) ≤
      ((A:ℚ)-r)*((B:ℚ)-r))
    (hChart : (N:ℚ)+D - loss - (if bridged then (2:ℚ)-min (r-1 : ℚ) 2 else 0) ≤ codim) :
    ((r * (A+B-r)-1 : ℕ) : ℚ) < codim := by
  have hD : (N:ℚ)+(D:ℚ)=(A:ℚ)*(B:ℚ) := by exact_mod_cast hDim
  have hs : r ≤ A+B := by omega
  have hNon : (((A+B-r : ℕ) : ℚ)) = (A:ℚ)+B-r := by
    rw [Nat.cast_sub hs,Nat.cast_add]
  have hOne : 1 ≤ r*(A+B-r) := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [Nat.cast_sub hOne,Nat.cast_mul,hNon,Nat.cast_one]
  nlinarith

#print axioms g9_signed_actual_budget0005
end RectangularH3.ThirdG9
