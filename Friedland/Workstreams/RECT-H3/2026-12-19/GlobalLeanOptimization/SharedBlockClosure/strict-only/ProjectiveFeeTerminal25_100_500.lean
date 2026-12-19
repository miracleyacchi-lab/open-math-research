import HigherNormalizedCharge142
namespace RectangularH3.Projective

def actualProjectiveFee25500 (w g : ℕ) : ℕ :=
  7 * (if w < 97 then 117-w else 123-w) * g

private theorem projective_25500_integer_scalar (w g F : ℤ)
    (hw : 0<w) (hF : 493≤F) (h1 : 5*w+1972<3*F) (h2 : w+F≤993) :
    (w+g)*(493-(w+g)) <
      (F-7*w)*g + max 0 (1+2007*w-500*(w+g)) := by
  by_cases hg : 3*w≤g
  · let h := g-3*w
    have hh : 0≤h := sub_nonneg.mpr hg
    have ha : w*(5*w+1972-3*F)<0 := mul_neg_of_pos_of_neg hw (sub_neg.mpr h1)
    have hb : (493-F-w)*h≤0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hh
    have hd : (w+g)*(493-(w+g))-(F-7*w)*g =
        w*(5*w+1972-3*F)+(493-F-w)*h-h^2 := by dsimp [h]; ring
    have hsq : 0≤h^2 := sq_nonneg _
    have hmax : 0≤max 0 (1+2007*w-500*(w+g)) := le_max_left _ _
    omega
  · let h := 3*w-g
    have hh : 0≤h := by dsimp [h]; omega
    have ha : w*(5*w+1972-3*F)<0 := mul_neg_of_pos_of_neg hw (sub_neg.mpr h1)
    have hb : (w+F-993)*h≤0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hh
    have hd : (w+g)*(493-(w+g))-(F-7*w)*g-(1+2007*w-500*(w+g)) =
        w*(5*w+1972-3*F)-7*w-1+(w+F-993)*h-h^2 := by dsimp [h]; ring
    have hsq : 0≤h^2 := sq_nonneg _
    have hmax : 1+2007*w-500*(w+g)≤max 0 (1+2007*w-500*(w+g)) := le_max_right _ _
    omega

/-- The contact-budget side inequality (B) or (C) is not needed at this
particular actual PROJECTIVE leaf: the common incurred fee alone
together with the true motion charge yields the strict contradiction. -/
theorem actual_projective_25_100_500_fee_contradiction
    (w g : ℕ) (hw : 0 < w) (hwL : w < 123) (hpg : w+g≤493)
    (hA : actualProjectiveFee25500 w g + (1+2007*w-500*(w+g)) ≤
      (w+g)*(493-(w+g))) : False := by
  let F₀ : ℕ := if w<97 then 819 else 861
  have hwF : 7*w≤F₀ := by dsimp [F₀]; split <;> omega
  have hfee : actualProjectiveFee25500 w g = (F₀-7*w)*g := by
    unfold actualProjectiveFee25500 F₀
    by_cases h : w < 97 <;> simp [h,Nat.mul_sub_left_distrib]
  have hh := projective_25500_integer_scalar (w:ℤ) g F₀ (by exact_mod_cast hw)
    (by dsimp [F₀]; split <;> omega) (by dsimp [F₀]; split <;> omega)
    (by dsimp [F₀]; split <;> omega)
  rw [hfee] at hA
  have hA' : ((↑((F₀-7*w)*g + (1+2007*w-500*(w+g)))) : ℤ) ≤
      ↑((w+g)*(493-(w+g))) := by exact_mod_cast hA
  have hm : ((↑(1+2007*w-500*(w+g)) : ℤ)) =
      max 0 (1+2007*(w:ℤ)-500*((w:ℤ)+g)) := by omega
  rw [Nat.cast_add,hm] at hA'
  simp only [Nat.cast_mul,Nat.cast_sub hwF,Nat.cast_sub hpg,Nat.cast_add,Nat.cast_ofNat] at hA'
  exact (not_lt_of_ge hA') hh

#print axioms actual_projective_25_100_500_fee_contradiction
end RectangularH3.Projective
