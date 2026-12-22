import ThirdShiftCapacity102
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.EarlyTransport46.OddShortTail2159

theorem slot_bound {m t q : ℕ} (hm : 3≤m) (ht : 7≤t) (hq : q≤2*m) :
    2*((q+t-1)/t)≤m := by
  have hb := directFour_ceil_width102 (by decide : 0<7) ht (show q≤2*m+1 by omega)
  omega

theorem demand_bound {h e m U V : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m)
    (hU : U≤1) (hV : V≤1) (hS : 1≤U+V) :
    (((2*m+1-(m+U))*(2*m+(h*4+e)-((m+U)+(m+V))):ℕ):ℤ) -
    ((((h*4+e)*m+(3*h+e))-(m+U)-(m+V):ℕ) : ℤ) ≤
    (if U=0 then ((m+h:ℕ):ℤ) else if V=0 then ((m+1-h:ℕ):ℤ) else 0) := by
  have hR : 3*m≤(h*4+e)*m := Nat.mul_le_mul_right m (by omega)
  simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m+1 by omega),
    Nat.cast_sub (show (m+U)+(m+V)≤2*m+(h*4+e) by omega),
    Nat.cast_sub (show m+V≤(h*4+e)*m+(3*h+e)-(m+U) by omega),
    Nat.cast_sub (show m+U≤(h*4+e)*m+(3*h+e) by omega),
    Nat.cast_sub (show h≤m+1 by omega)]
  push_cast
  by_cases hz : U=0
  · have hv : V=1 := by omega
    rw [if_pos hz]
    simp only [hz,hv,Nat.cast_zero,Nat.cast_one]
    ring_nf
    omega
  · have hu : U=1 := by omega
    by_cases hv : V=0
    · rw [if_neg hz,if_pos hv]
      simp only [hu,hv,Nat.cast_zero,Nat.cast_one]
      ring_nf
      omega
    · have hv' : V=1 := by omega
      rw [if_neg hz,if_neg hv]
      simp only [hu,hv',Nat.cast_one]
      ring_nf
      omega
#print axioms slot_bound
#print axioms demand_bound
end RectangularH3.EarlyTransport46.OddShortTail2159
