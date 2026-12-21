import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.LowDeficit

/-- On the proper-support sqrt region the uncharged static Schubert
movement bound (the original Formula 4) already contradicts the
numerical parameters. Thus no moving-support dimension charge is
needed for this particular region. The statement does not supply
the genuine static incidence or contact hypotheses. -/
theorem higher_sqrt_static_formula4_excluded1031
    (a b E c k : ℚ) (hb : 65 ≤ b) (hab : a ≤ b) (hE : 2*b < E)
    (hQ : 4*E < 5*(a+b-2))
    (hc : (a*b-E-1)*(a+b-2) < c*(E+1))
    (hk : 4*b ≤ k^2) (hk0 : 0 ≤ k)
    (hsqrt : a+b-2 < (E-(a+b-2))^2 - 2*(E-(a+b-2))) :
    let L := a+b-2
    let f := E-L
    let u := f/L
    k*u ≥ (1+u)*(1/(1-L/c)+u) := by
  dsimp only
  set L := a+b-2 with hLdef
  set f := E-L with hfdef
  let u := f/L
  have hL : 0 < L := by linarith
  have hf : 0 < f := by linarith
  have hu : 0 < u := div_pos hf hL
  have hu' : u < 1/4 := (div_lt_iff₀ hL).2 (by linarith)
  have ha : 39 ≤ a := by linarith
  have hA : 0 ≤ (a-39)*b := mul_nonneg (by linarith) (by linarith)
  have hB : 11*(E+1) < a*b-E-1 := by nlinarith only [hA,hQ,hab,hb]
  have hprod := mul_lt_mul_of_pos_right hB hL
  have hcL : (a*b-E-1)*L < c*(E+1) := by simpa only [hLdef] using hc
  have hC : (11*L)*(E+1) < c*(E+1) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hprod.trans hcL
  have hCl : 11*L < c := lt_of_mul_lt_mul_right hC (by linarith)
  have hcp : 0 < c := by linarith
  have hrat : L/c ≤ 1/11 := (div_le_iff₀ hcp).2 (by linarith)
  let α := 1-L/c
  have hα : 0 < α := by dsimp [α]; linarith
  have hI : 1/α ≤ 11/10 := (div_le_iff₀ hα).2 (by dsimp [α]; linarith)
  have hf2 : L < f^2 := by linarith
  have hL2 : (L/f)^2 < L := by
    rw [div_pow]
    exact (div_lt_iff₀ (pow_pos hf 2)).2 (by
      nlinarith only [mul_lt_mul_of_pos_left hf2 hL])
  have hk14 : 14 ≤ k := by
    by_contra! h
    nlinarith only [hb,hk,h,mul_le_mul_of_nonneg_right h.le hk0]
  have hroot : (L/f)^2 < (3*k/4)^2 := by nlinarith only [hL2,hk,hab,hLdef]
  have hroot' : L/f ≤ 3*k/4 := by
    by_contra! h
    nlinarith only [hroot,mul_pos (sub_pos.mpr h)
      (show 0 < L/f+3*k/4 by linarith [div_pos hL hf])]
  have hInv : 1/u ≤ 3*k/4 := by simpa [u,one_div,inv_div] using hroot'
  have hMix : (1/α)*(1/u) ≤ (11/10)*(3*k/4) :=
    mul_le_mul hI hInv (by exact (one_div_pos.mpr hu).le) (by norm_num)
  change (1+u)*(1/α+u) ≤ k*u
  apply (div_le_iff₀ hu).mp
  have hform : ((1+u)*(1/α+u))/u = 1+u+1/α+(1/α)*(1/u) := by
    field_simp [hu.ne',hα.ne']; ring
  rw [hform]
  linarith

#print axioms higher_sqrt_static_formula4_excluded1031
end RectangularH3.LowDeficit
