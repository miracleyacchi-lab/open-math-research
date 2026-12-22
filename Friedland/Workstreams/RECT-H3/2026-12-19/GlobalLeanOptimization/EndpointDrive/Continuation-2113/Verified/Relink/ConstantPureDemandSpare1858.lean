import MidSpareCritical
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46

/-- A constant one-class candidate gives an existing Spare slice; the
constant-quota branch adds no new residual evidence to the official root. -/
theorem constant_pure_demand_spare1858 {a b c r m : ℕ}
    (ha : 0<a) (hcount : r=a*m) (hb : m≤b) (hfull : b≤2*m)
    (hc : 2*m≤c) (hr : 2*m≤r) (hbc : 2≤b+c)
    (h : (((b-m)*(c-2*m) : ℕ) : ℤ) - ((r-2*m : ℕ) : ℤ) ≤
      (((2*m-b)*m : ℕ) : ℤ)) : Packet.Multi.Spare.Slice a b c r := by
  have hm : r/a=m := by rw [hcount,Nat.mul_div_cancel_left m ha]
  change b*c ≤ r+(r/a)*(b+c-2)
  rw [hm]
  simp only [Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub hc,Nat.cast_sub hr,Nat.cast_sub hfull,Nat.cast_ofNat] at h
  have he : (b:ℤ)*c - ((r:ℤ) + m*((b:ℤ)+c-2)) =
      (((b:ℤ)-m)*((c:ℤ)-2*m)-((r:ℤ)-2*m)) - ((2*(m:ℤ)-b)*m) := by ring
  have hh : (b:ℤ)*c ≤ (r:ℤ) + m*((b:ℤ)+c-2) :=
    sub_nonpos.mp (he.trans_le (sub_nonpos.mpr h))
  have hg : ((b*c : ℕ) : ℤ) ≤ ((r+m*(b+c-2) : ℕ) : ℤ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hbc,Nat.cast_add]
    exact hh
  exact_mod_cast hg

#print axioms constant_pure_demand_spare1858
end RectangularH3.EarlyTransport46
