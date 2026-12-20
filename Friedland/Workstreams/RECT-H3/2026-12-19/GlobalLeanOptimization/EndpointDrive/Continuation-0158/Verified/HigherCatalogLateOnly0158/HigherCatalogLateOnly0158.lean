import MidSpareCritical

namespace RectangularH3
open scoped Nat

/-- Every literal HIGHER catalogue entry has already passed the EARLY
boundary. In particular the a≤12 catalogue remainder is FIRSTAXES,
not an already proved EARLY or SIX_ONE case. -/
theorem higher_catalog_late_only_0158 {a b c : ℕ}
    (_hs : Strict a b c) (ha : 9≤a) (hb : 65≤b)
    (hE : deficit a b c ≤ 3*b) : L a b + 5 ≤ c := by
  by_contra! hc
  let l := L a b
  let s := 3*b+1
  have hl : l = a+b-2 := rfl
  have hll : 72≤l := by omega
  have h₀ : 9*b≤a*b := Nat.mul_le_mul_right _ ha
  have h₁ : 0≤((b:ℤ)-1)*((l:ℤ)-4) := mul_nonneg (by omega) (by omega)
  have h₂ : s*(2*l+4) ≤ a*b*l := by
    have h₃ := Nat.mul_le_mul_right l h₀
    have h₄ : (3*b+1)*(2*l+4) ≤ 9*b*l := by
      have hlz : (72:ℤ)≤(l:ℤ) := by exact_mod_cast hll
      have hbz : (65:ℤ)≤(b:ℤ) := by exact_mod_cast hb
      have hbl : 0≤(b:ℤ)*((l:ℤ)-4) := mul_nonneg (by omega) (by omega)
      have H : ((3*(b:ℤ)+1)*(2*(l:ℤ)+4)) ≤ 9*(b:ℤ)*(l:ℤ) := by
        nlinarith only [h₁,hlz,hbz,hbl]
      exact_mod_cast H
    exact h₄.trans h₃
  have hc' : c ≤ l+4 := by omega
  have hden : a+b+c-2 = l+c := by omega
  have hprod : s*(l+c) ≤ a*b*l :=
    (Nat.mul_le_mul_left s (by omega : l+c≤2*l+4)).trans h₂
  have hsab : s≤a*b := by omega
  have hsplit : a*b*c+s*(l+c) ≤ a*b*(l+c) := by
    rw [Nat.mul_add (a*b) l c]
    omega
  have hsplit' : a*b*(l+c) = (a*b-s)*(l+c)+s*(l+c) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hsab]
  have hbound : a*b*c ≤ (l+c)*(a*b-s) := by rw [Nat.mul_comm (l+c)]; omega
  have hr : expected a b c ≤ a*b-s := by
    unfold expected
    rw [hden]
    exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<l+c)).mpr hbound
  change a*b-expected a b c≤3*b at hE
  omega

#print axioms higher_catalog_late_only_0158
end RectangularH3
