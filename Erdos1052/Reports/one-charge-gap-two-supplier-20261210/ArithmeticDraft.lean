import Mathlib
/- Report-only arithmetic draft; not compiled or imported. -/
namespace Erdos1052OneChargeDraft

theorem two_supplier_large_charge (c e w1 w2 : ℕ)
    (hc : c ≤ 2) (he : 41 ≤ e) (h : e = c + w1 + w2) :
    20 ≤ w1 ∨ 20 ≤ w2 := by
  omega

theorem two_supplier_large_label (p : ℕ) (h : 2 * 5^20 ≤ p+1) :
    2^44+1 < p := by
  norm_num at h ⊢
  omega

theorem bounded_supplier_height (p w : ℕ)
    (hp : p ≤ 2^58) (h : 2 * 5^w ≤ p+1) : w ≤ 24 := by
  by_contra hn
  have hw : 25 ≤ w := by omega
  have hpow : (5:ℕ)^25 ≤ 5^w := pow_le_pow_right₀ (by norm_num) hw
  have hlarge : 2 * (5:ℕ)^25 ≤ p+1 :=
    (Nat.mul_le_mul_left 2 hpow).trans h
  norm_num at hp hlarge
  omega

#print axioms two_supplier_large_charge
#print axioms two_supplier_large_label
#print axioms bounded_supplier_height
end Erdos1052OneChargeDraft
