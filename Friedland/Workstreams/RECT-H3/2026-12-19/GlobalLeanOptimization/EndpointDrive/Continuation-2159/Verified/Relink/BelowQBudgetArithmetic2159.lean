import ThirdShiftCapacity102
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem below_special_slot_arith_2159 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) :
    (m+4*h-1)/(4*h)+2*((h*(2*h+1)+4*h-1)/(4*h))≤m := by
  have hp : 0<4*h := by omega
  have ha : 2*h+1≤4*((h+2)/2) := by omega
  have hprod : h*(2*h+1)≤(4*h)*((h+2)/2) := by
    calc
      _ ≤ h*(4*((h+2)/2)) := Nat.mul_le_mul_left h ha
      _ = _ := by ring
  have hq : (h*(2*h+1)+4*h-1)/(4*h)≤(h+2)/2 := by
    rw [←Nat.ceilDiv_eq_add_pred_div]
    exact (_root_.ceilDiv_le_iff_le_mul hp).2 hprod
  have hmprod : m≤(4*h)*(m-h-2) := by
    exact (show m≤8*(m-h-2) by omega).trans
      (Nat.mul_le_mul_right (m-h-2) (by omega))
  have hq0 : (m+4*h-1)/(4*h)≤m-h-2 := by
    rw [←Nat.ceilDiv_eq_add_pred_div]
    exact (_root_.ceilDiv_le_iff_le_mul hp).2 hmprod
  omega

theorem below_regular_slot_arith_2159 {m t q0 q1 : ℕ} (hm : 5≤m) (ht : 7≤t)
    (hq0 : q0≤m) (hq1 : q1≤m) :
    (q0+t-1)/t+2*((q1+t-1)/t)≤m-1 := by
  have h0 := directFour_ceil_width102 (by decide : 0<7) ht (show q0≤m+1 by omega)
  have h1 := directFour_ceil_width102 (by decide : 0<7) ht (show q1≤m+1 by omega)
  omega

theorem below_signed_arith_2159 {h m U V : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) (hS : U+V≤1) :
    (((2*m-(m+U))*(2*m+4*h-((m+U)+(m+V))) : ℕ):ℤ) -
      ((((4*h+1)*m+h)-(m+U)-(m+V) : ℕ):ℤ) ≤
      if U+V=0 then ((m-h:ℕ):ℤ) else 0 := by
  have hAm₂ : 3*m≤(4*h+1)*m := Nat.mul_le_mul_right m (by omega)
  simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
    Nat.cast_sub (show (m+U)+(m+V)≤2*m+4*h by omega),
    Nat.cast_sub (show m+V≤(4*h+1)*m+h-(m+U) by omega),
    Nat.cast_sub (show m+U≤(4*h+1)*m+h by omega),Nat.cast_sub (show h≤m by omega)]
  push_cast
  by_cases hz : U+V=0
  · have hU : U=0 := by omega
    have hV : V=0 := by omega
    rw [if_pos hz]
    simp [hU,hV]; ring_nf; omega
  · have hsum : (U:ℤ)+V=1 := by omega
    have hnonneg : 0≤(U:ℤ)*(4*(h:ℤ)-1) := mul_nonneg (by positivity) (by omega)
    have hmult := congrArg (fun x : ℤ => (m:ℤ)*x) hsum
    have hmult' := congrArg (fun x : ℤ => (U:ℤ)*x) hsum
    simp only [hz,if_false]
    nlinarith only [hsum,hnonneg,hmult,hmult',show (2:ℤ)≤h by omega]
#print axioms below_special_slot_arith_2159
#print axioms below_regular_slot_arith_2159
#print axioms below_signed_arith_2159
end RectangularH3.EarlyTransport46
