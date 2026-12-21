import OfficialAfterHigherStaticBudget2018

namespace RectangularH3.Backwards107
open scoped Nat

/-- All positive denominators in the actual no-discount inequality are
discharged before replacing the rational inequality by an integer bound. -/
theorem higher_opposite_integer_iff_2123 {l e c k : ℕ}
    (hl : 0<l) (he : l<e) (hc : e<c) :
    (let Lq : ℚ := l
     let f : ℚ := (e-l : ℕ)
     (1+f/Lq)*(1/(1-Lq/c)+f/Lq) ≤ (k:ℚ)*(f/Lq)) ↔
    e*(c*l+(e-l)*(c-l)) ≤ k*((e-l)*l*(c-l)) := by
  change (1+((e-l:ℕ):ℚ)/(l:ℚ))*(1/(1-(l:ℚ)/(c:ℚ))+((e-l:ℕ):ℚ)/(l:ℚ)) ≤
    (k:ℚ)*(((e-l:ℕ):ℚ)/(l:ℚ)) ↔ _
  have hlq : (0:ℚ) < l := by exact_mod_cast hl
  have hcl : l<c := he.trans hc
  have hcq : (0:ℚ) < c := by exact_mod_cast (show 0<c by omega)
  have hclq : (0:ℚ) < (c:ℚ)-l := by
    exact sub_pos.mpr (by exact_mod_cast hcl)
  have heq : ((e-l:ℕ):ℚ) = (e:ℚ)-l := Nat.cast_sub he.le
  have hcsub : ((c-l:ℕ):ℚ) = (c:ℚ)-l := Nat.cast_sub hcl.le
  let den : ℚ := (l:ℚ)*(l:ℚ)*((c:ℚ)-l)
  have hden : 0<den := mul_pos (mul_pos hlq hlq) hclq
  rw [← mul_le_mul_iff_of_pos_right hden]
  have hlhs : (1+((e-l:ℕ):ℚ)/(l:ℚ))*(1/(1-(l:ℚ)/(c:ℚ))+((e-l:ℕ):ℚ)/(l:ℚ))*den =
      (e:ℚ)*((c:ℚ)*l+((e-l:ℕ):ℚ)*((c-l:ℕ):ℚ)) := by
    have hlast : 1-(l:ℚ)/(c:ℚ) ≠ 0 := by
      apply ne_of_gt
      apply sub_pos.mpr
      rw [div_lt_one hcq]
      exact_mod_cast hcl
    dsimp only [den]
    rw [heq,hcsub]
    field_simp [hlq.ne',hcq.ne',hlast,hclq.ne']
    ring
  have hrhs : (k:ℚ)*(((e-l:ℕ):ℚ)/(l:ℚ))*den =
      (k:ℚ)*(((e-l:ℕ):ℚ)*l*((c-l:ℕ):ℚ)) := by
    dsimp only [den]
    rw [hcsub]
    field_simp [hlq.ne']
  rw [hlhs,hrhs]
  exact_mod_cast (show
    (e*(c*l+(e-l)*(c-l)) ≤ k*((e-l)*l*(c-l))) ↔
      (e*(c*l+(e-l)*(c-l)) ≤ k*((e-l)*l*(c-l))) from Iff.rfl)

#print axioms higher_opposite_integer_iff_2123
end RectangularH3.Backwards107
