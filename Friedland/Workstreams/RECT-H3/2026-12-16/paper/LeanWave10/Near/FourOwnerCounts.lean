import FourOwnerDemand

namespace RectangularH3.FourOwner
open scoped Nat BigOperators

def fourLow (b t : ℕ) : ℕ := (2*b+t)/4
def fourRem (b t : ℕ) : ℕ := (2*b+t)%4
def fourHigh (a b t : ℕ) : ℕ := (a*fourRem b t) ⌈/⌉ 4

theorem split_rounding (a b t : ℕ) :
    (a*(2*b+t)) ⌈/⌉ 4 = a*fourLow b t + fourHigh a b t := by
  have h : 2*b+t=4*fourLow b t + fourRem b t := by
    unfold fourLow fourRem
    omega
  rw [show a*(2*b+t) = (a*fourLow b t)*4 + a*fourRem b t by
    calc
      a*(2*b+t) = a*(4*fourLow b t + fourRem b t) := congrArg (a*·) h
      _ = _ := by ring]
  unfold fourHigh
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  have S : (a*fourLow b t*4+a*fourRem b t+4-1) =
      (a*fourRem b t+4-1)+(a*fourLow b t)*4 := by omega
  rw [S,Nat.add_mul_div_right (a*fourRem b t+4-1) (a*fourLow b t) (by decide : 0<4)]
  omega

theorem high_window_capacity {a b t : ℕ} (ha : 4≤a) :
    fourHigh a b t<a ∧ a*fourRem b t≤4*fourHigh a b t := by
  have hr : fourRem b t<4 := Nat.mod_lt _ (by decide)
  unfold fourHigh
  refine ⟨?_,(ceilDiv_le_iff_le_mul (by decide : 0<4)).1 le_rfl⟩
  have h₁ := Nat.mul_le_mul_left a (show fourRem b t≤3 by omega)
  have h₂ : 3*a≤4*(a-1) := by omega
  have h₃ : (a*fourRem b t) ⌈/⌉ 4 ≤ a-1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0<4)).2 (by omega)
  omega

theorem counts_exact {a b c t : ℕ} (hs : Strict a b c) (ht : c=L a b+t)
    (htp : 0<t) (hw : (a*t-1)*(2*a-4+t)<2*b) :
    expected a b c = a*fourLow b t + fourHigh a b t := by
  rw [critical_rounding hs ht htp hw,split_rounding]

theorem gap_sign {b t : ℕ} (ht : 0<t) :
    ((2 : ℤ)*fourLow b t - b = -1 ↔ t=1 ∧ b%2=1) ∧
    (-1≤(2 : ℤ)*fourLow b t-b) ∧
    ((2 : ℤ)*fourLow b t-b≤t/2) := by
  unfold fourLow
  omega

/-- At the exact rounded rank each four-owner window has the required floor
bit mass. No finite search of residue classes or boundary parities. -/
theorem cyclic_window {a b t : ℕ} (ha : 4≤a) (i : ℤ) :
    let h : ℤ := fourHigh a b t
    let y : ℤ := fourRem b t
    y ≤ bit a h i+bit a h (i+1)+bit a h (i+2)+bit a h (i+3) := by
  have H := (high_window_capacity (b:=b) (t:=t) ha).2
  have hh : (fourRem b t:ℤ)*a≤4*(fourHigh a b t:ℤ) := by
    exact_mod_cast (by simpa [Nat.mul_comm (fourRem b t) a] using H :
      fourRem b t*a≤4*fourHigh a b t)
  exact bits_four_least (by omega) hh i

#print axioms counts_exact
#print axioms gap_sign
#print axioms cyclic_window
end RectangularH3.FourOwner
