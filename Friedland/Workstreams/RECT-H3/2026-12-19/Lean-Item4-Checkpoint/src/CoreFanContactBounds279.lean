import CoreFanChargeBridge276
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read the actual two contact inequalities without replacing the
integer contact width or the number of selected marks by estimates. -/
namespace RectangularH3.FortyEight.SmallWide

theorem core_low_contact_scaled279
    {l c u w g m : ℝ} (hl : 0<l) (hc : l<c) (hw : 0<w) (hwL : w<l)
    (hg : 0<g)
    (hBasic : u*(c-l)*w≤(c-w)*g)
    (hExact : u-g/w≤m/(c-l)) (hm : m≤l-w) :
    u/(1+l/(c-l)) ≤ g/w ∧ (u-g/w)/(1-w/l) ≤ l/(c-l) := by
  have hd : 0<c-l := sub_pos.mpr hc
  have hcp : 0<c := hl.trans hc
  have hD : 0<1+l/(c-l) := by positivity
  have hn : 0<1-w/l := sub_pos.mpr ((div_lt_iff₀ hl).2 (by linarith))
  have hH : u*(c-l)*w≤c*g :=
    hBasic.trans (mul_le_mul_of_nonneg_right (by linarith) hg.le)
  constructor
  · apply (div_le_div_iff₀ hD hw).2
    have ht : g*(1+l/(c-l)) = c*g/(c-l) := by field_simp [hd.ne']; ring
    rw [ht]
    apply (le_div_iff₀ hd).2
    calc
      u*w*(c-l) = u*(c-l)*w := by ring
      _ ≤ c*g := hH
  · apply (div_le_iff₀ hn).2
    have hB : l/(c-l)*(1-w/l)=(l-w)/(c-l) := by
      field_simp [hd.ne',hl.ne']
    rw [hB]
    exact hExact.trans ((div_le_div_iff_of_pos_right hd).2 hm)

theorem coreFan_low_fee279 {a b c w g k : ℕ}
    (hw : 0<w) (hwl : w<L a b) (hg : 0<g) (hc : L a b<c)
    (hk : (k:ℝ)=((⌈(deficit a b c:ℝ)/L a b +
        max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2)
    (m : ℝ) (hm : m≤(L a b:ℝ)-w)
    (hb : ((deficit a b c:ℝ)/L a b-1)*((c:ℝ)-L a b)*w≤((c:ℝ)-w)*g)
    (he : (deficit a b c:ℝ)/L a b-1-(g:ℝ)/w≤m/((c:ℝ)-L a b)) :
    coreFanFee276 a b c w g (k*(L a b-w)*g) := by
  have hl : (0:ℝ)<L a b := by exact_mod_cast (show 0<L a b by omega)
  obtain ⟨h₁,h₂⟩ := core_low_contact_scaled279 hl (by exact_mod_cast hc)
    (by exact_mod_cast hw) (by exact_mod_cast hwl) (by exact_mod_cast hg) hb he hm
  unfold coreFanFee276
  dsimp only
  rw [← hk]
  refine Or.inl ⟨h₁,fun _ => h₂,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hwl.le]

theorem coreFan_high_fee279 {a b c w g k : ℕ}
    (ha : 2≤a+b) (hl : 0<L a b) (hk₁ : 1≤k) (hk₂ : 2*k≤b+1)
    (hwidth : b-k+1≤L a b-w) (hw : w<L a b)
    (hkb : k≤b)
    (hk : (k:ℝ)=((⌈(deficit a b c:ℝ)/L a b +
        max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2) :
    coreFanFee276 a b c w g (k*(L a b-w-k+1)*g) := by
  have hlr : (0:ℝ)<L a b := by exact_mod_cast hl
  have hLshape : (L a b:ℝ) = (a:ℝ)+b-2 := by simp [L,Nat.cast_sub ha]
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk₁
  have hwk : k≤L a b-w := by omega
  have hbpos : 0<(b:ℝ)-k+1 := by
    have : (k:ℝ)≤b := by exact_mod_cast hkb
    linarith
  have hwidthr : (b:ℝ)-k+1≤(L a b:ℝ)-w := by
    have hh : ((b-k+1:ℕ):ℝ)≤((L a b-w:ℕ):ℝ) := by exact_mod_cast hwidth
    simpa only [Nat.cast_add,Nat.cast_sub hkb,Nat.cast_sub hw.le,Nat.cast_one] using hh
  unfold coreFanFee276
  dsimp only
  rw [←hk]
  refine Or.inr ⟨(div_le_div_iff_of_pos_right hlr).2 (by linarith),hkr,hbpos,hwidthr,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hwk,Nat.cast_sub hw.le,Nat.cast_one]

#print axioms coreFan_low_fee279
#print axioms coreFan_high_fee279
end RectangularH3.FortyEight.SmallWide
