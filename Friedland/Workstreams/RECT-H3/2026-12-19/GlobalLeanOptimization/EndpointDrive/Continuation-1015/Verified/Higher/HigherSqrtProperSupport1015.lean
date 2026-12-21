import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

namespace RectangularH3.LowDeficit

/-- The sqrt no-discount range never has full Gale support.  The
strict lower critical inequality forces c > E.  Since p ≤ E, the
proper-support identity Z=P applies throughout this range. -/
theorem higher_sqrt_forces_proper_support1015
    (a b E c : ℚ) (hb : 65 ≤ b) (hab : a ≤ b) (hE : 2*b < E)
    (hQ : 4*E < 5*(a+b-2))
    (hc : (a*b-E-1)*(a+b-2) < c*(E+1)) :
    E < c := by
  set L := a+b-2 with hLdef
  have hL : 0 < L := by linarith
  have hEn : 0 < E+1 := by linarith
  have ha : 39 ≤ a := by linarith
  have hprod : 0 ≤ (a-39)*b :=
    mul_nonneg (by linarith) (by linarith)
  have hm : 2*(E+1) < a*b-E-1 := by nlinarith only [hprod,hQ,hab,hb,hLdef]
  have hmul := mul_lt_mul_of_pos_right hm hL
  have hh : (2*L)*(E+1) < c*(E+1) := by nlinarith only [hmul,hc,hLdef]
  have hcl : 2*L < c := lt_of_mul_lt_mul_right hh hEn.le
  exact (by linarith : E < 2*L).trans hcl

/-- On this branch the genuine proper-support contact identity
directly identifies Z with P, so the support jet is the Z jet. -/
theorem higher_sqrt_actual_flag_eq_support1015
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (a b E c : ℕ) (hb : (65:ℚ) ≤ b) (hab : (a:ℚ) ≤ b)
    (hE : 2*(b:ℚ) < E) (hQ : 4*(E:ℚ) < 5*((a:ℚ)+b-2))
    (hc : ((a:ℚ)*b-E-1)*((a:ℚ)+b-2) < (c:ℚ)*((E:ℚ)+1))
    (hV : Module.finrank ℂ V = E) (P Z : Submodule ℂ V)
    (hproper : Module.finrank ℂ P < c → Z = P) :
    Z = P := by
  apply hproper
  have hec : E < c := by
    exact_mod_cast (higher_sqrt_forces_proper_support1015 (a:ℚ) (b:ℚ) (E:ℚ) (c:ℚ)
      hb hab hE hQ hc)
  exact (hV ▸ (Submodule.finrank_le P)).trans_lt hec

#print axioms higher_sqrt_forces_proper_support1015
#print axioms higher_sqrt_actual_flag_eq_support1015
end RectangularH3.LowDeficit
