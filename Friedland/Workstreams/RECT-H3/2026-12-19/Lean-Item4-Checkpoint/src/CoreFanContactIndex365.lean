import CoreFanContactBounds279

/-! The contact flag cut index is bounded by the same k used in the
small-wide fee branch, without sampling another case. -/
namespace RectangularH3.FortyEight.SmallWide

theorem fan_smallwide_contact_cut365 {a b c : ℕ}
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) :
    (⌈(deficit a b c:ℝ)/((b:ℝ)-1)⌉ : ℤ) ≤
      (⌈(deficit a b c:ℝ)/L a b +
        max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ)+1 := by
  let l : ℝ := L a b
  let E : ℝ := deficit a b c
  have hAB : 2≤a+b := by omega
  have hL : l=(a:ℝ)+b-2 := by simp [l,L,Nat.cast_sub hAB]
  have haR : (13:ℝ)≤a := by exact_mod_cast ha
  have hAR : (a:ℝ)≤24 := by exact_mod_cast hA
  have hbR : (600:ℝ)≤b := by exact_mod_cast hb
  have hb₀ : (0:ℝ)<b-1 := by linarith
  have hl : 0<l := by linarith
  have hbl : (b:ℝ)≤l := by linarith
  have hEab : E≤(a:ℝ)*b := by
    dsimp [E]
    exact_mod_cast (show deficit a b c≤a*b from Nat.sub_le _ _)
  have hQ : E/l≤24 := (div_le_iff₀ hl).2
    (hEab.trans <| (mul_le_mul_of_nonneg_right hAR (by linarith)).trans
      (mul_le_mul_of_nonneg_left hbl (by norm_num)))
  have hM : E/l*((a:ℝ)-1)≤24*23 :=
    mul_le_mul hQ (by linarith) (by linarith) (by norm_num)
  have hEL : E/l*l=E := div_mul_cancel₀ _ hl.ne'
  have hfrac : E/((b:ℝ)-1)≤E/l+1 := by
    apply (div_le_iff₀ hb₀).2
    rw [show (E/l+1)*((b:ℝ)-1) = E/l*l-E/l*((a:ℝ)-1)+(b-1) by rw [hL]; ring]
    linarith only [hM,hEL,hbR]
  change (⌈E/((b:ℝ)-1)⌉ : ℤ) ≤
    (⌈E/l+max 0 (l/((c:ℝ)-l)-1)⌉ : ℤ)+1
  apply Int.ceil_le.mpr
  rw [Int.cast_add,Int.cast_one]
  have hceil := Int.le_ceil (E/l+max 0 (l/((c:ℝ)-l)-1))
  have hmax := le_max_left (0:ℝ) (l/((c:ℝ)-l)-1)
  linarith only [hfrac,hceil,hmax]

#print axioms fan_smallwide_contact_cut365
end RectangularH3.FortyEight.SmallWide
