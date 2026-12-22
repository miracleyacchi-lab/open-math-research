import BelowQBudgetArithmetic2159
namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem below_two_special_slot2253 {h m t q0 q1 : ℕ} (hh : 2≤h) (hm : 2*h+1≤m)
    (ht : 4*h≤t) (hq0 : q0≤m) (hq1 : q1≤h*(2*h+1)) :
    (q0+t-1)/t+2*((q1+t-1)/t)≤m := by
  have ht0 : 0<t := by omega
  have hh0 : 0<4*h := by omega
  have hc (q Q : ℕ) (hQ : q≤Q) :
      (q+t-1)/t ≤ (Q+4*h-1)/(4*h) := by
    rw [←Nat.ceilDiv_eq_add_pred_div,←Nat.ceilDiv_eq_add_pred_div]
    have h1 := (_root_.ceilDiv_le_iff_le_mul hh0).1 (show Q ⌈/⌉ (4*h) ≤ Q ⌈/⌉ (4*h) from le_rfl)
    exact (_root_.ceilDiv_le_iff_le_mul ht0).2
      (hQ.trans (h1.trans (Nat.mul_le_mul_right _ ht)))
  have h1 := hc q0 m hq0
  have h2 := hc q1 (h*(2*h+1)) hq1
  have hb := below_special_slot_arith_2159 hh hm
  omega

theorem below_two_signed_arith2253 {h m U V : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) (hS : U+V≤1) :
    (((2*m-(m+U))*(2*m+4*h+1-((m+U)+(m+V))) : ℕ):ℤ) -
      ((((4*h+2)*m+h)-(m+U)-(m+V) : ℕ):ℤ) ≤
      if U+V=0 then ((m-h:ℕ):ℤ) else 0 := by
  have hAm₂ : 3*m≤(4*h+2)*m := Nat.mul_le_mul_right m (by omega)
  simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
    Nat.cast_sub (show (m+U)+(m+V)≤2*m+4*h+1 by omega),
    Nat.cast_sub (show m+V≤(4*h+2)*m+h-(m+U) by omega),
    Nat.cast_sub (show m+U≤(4*h+2)*m+h by omega),Nat.cast_sub (show h≤m by omega)]
  push_cast
  by_cases hz : U+V=0
  · have hU : U=0 := by omega
    have hV : V=0 := by omega
    rw [if_pos hz]
    simp [hU,hV]; ring_nf; omega
  · have hsum : (U:ℤ)+V=1 := by omega
    have hnonneg : 0≤(U:ℤ)*(4*(h:ℤ)) := mul_nonneg (by positivity) (by omega)
    have hmult := congrArg (fun x : ℤ => (m:ℤ)*x) hsum
    have hmult' := congrArg (fun x : ℤ => (U:ℤ)*x) hsum
    simp only [hz,if_false]
    nlinarith only [hsum,hnonneg,hmult,hmult',show (2:ℤ)≤h by omega]
#print axioms below_two_special_slot2253
#print axioms below_two_signed_arith2253
end RectangularH3.EarlyTransport46
