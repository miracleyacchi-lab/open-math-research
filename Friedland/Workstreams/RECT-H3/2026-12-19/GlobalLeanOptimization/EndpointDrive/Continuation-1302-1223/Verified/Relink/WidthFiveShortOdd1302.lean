import WidthEvenRay1225
import FirstAxis556Grid2113
namespace RectangularH3.WidthStep
open scoped Nat

/-- Exact short-third-edge rank for the odd width ray at a=5, d=1.
The first width is the already verified physical point (5,5,6;11). -/
theorem expected_five_short_odd1302 (n : ℕ) :
    expected 5 (5+2*n) (6+2*n)=11+5*n := by
  change 5*(5+2*n)*(6+2*n) ⌈/⌉ (5+(5+2*n)+(6+2*n)-2)=11+5*n
  rw [ceil_eq_iff (by omega : 0<5+(5+2*n)+(6+2*n)-2) (by omega : 0<11+5*n)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 2≤5+(5+2*n)+(6+2*n) by omega),
      Nat.cast_sub (show 1≤11+5*n by omega)]
    ring_nf
    omega
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 2≤5+(5+2*n)+(6+2*n) by omega)]
    ring_nf
    omega

/-- Actual ray, using the accepted quotient width proof rather than
new finite fields or a rank-only transport. -/
theorem grid_five_short_odd1302 {b : ℕ} (hb : 5≤b) (ho : b%2=1) :
    GridSpan 5 b (b+1) (expected 5 b (b+1)) := by
  obtain ⟨n,hn⟩ : ∃ n, b=5+2*n := ⟨(b-5)/2,by omega⟩
  have h : ∀ n : ℕ,GridSpan 5 (5+2*n) (6+2*n) (11+5*n) := by
    intro n
    induction n with
    | zero => exact FirstAxis556.grid_5_5_6_2113
    | succ j ih =>
      have hM : (5+2*j)+(6+2*j)-2*(2*(11+5*j)/5)≤5-2 := by omega
      have h := width_step_margin1140 (a:=5) (b:=5+2*j) (c:=6+2*j)
        (by decide) (by omega) (by omega) hM ih
      convert h using 1 <;> omega
  rw [hn,show 5+2*n+1=6+2*n by omega,expected_five_short_odd1302]
  exact h n

#print axioms expected_five_short_odd1302
#print axioms grid_five_short_odd1302
end RectangularH3.WidthStep
