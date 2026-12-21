import HigherActualT0Grid1759
import HigherSqrtProperSupport1015
import HigherSqrtCoreBudget1759

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open scoped Nat

/-- The original wide, square-root, no-discount HIGHER branch. The
hypotheses characterize only the arithmetic situation; the actual
physical chart, normal-rank point and contact argument are supplied. -/
theorem higher_actual_wide_sqrt_grid1759
    {a b c : ℕ} (hs : Strict a b c) (hb : 350 ≤ b)
    (hE : 2*b < deficit a b c) (hQ : 4*deficit a b c < 5*L a b)
    (hGap : let f : ℚ := (deficit a b c - L a b : ℕ); (L a b:ℚ) < f^2-2*f) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hab := hs.ordered₁
  let E := deficit a b c
  let r := expected a b c
  let f := E-L a b
  let k := (4*b-1).sqrt + 1
  let n := k-3
  let B := b-k
  have hL : L a b = (a-1)+(b-1) := by unfold L; omega
  have hLq : (L a b:ℚ) = (a:ℚ)+b-2 := by
    unfold L
    rw [Nat.cast_sub (by omega : 2 ≤ a+b)]
    simp only [Nat.cast_add,Nat.cast_ofNat]
  have hEpos : L a b < E := by change 2*b < E at hE; omega
  have hEbound : E ≤ 2*L a b := by change 4*E < 5*L a b at hQ; omega
  have hLQ : 4*E < 5*(a+b-2) := hQ
  obtain ⟨hklo,hka,hbB,hCoreA,hkT,hCap,hE2,hE3,hRoom⟩ :=
    higher_sqrt_core_budget1759 a b E hb hab hE hLQ
  have hbq : (65:ℚ) ≤ b := by exact_mod_cast (show 65 ≤ b by omega)
  have habq : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hEq : 2*(b:ℚ) < E := by exact_mod_cast hE
  have hQq : 4*(E:ℚ) < 5*((a:ℚ)+b-2) := by
    rw [← hLq]
    exact_mod_cast hQ
  have hDen : a+b+c-2 = L a b+c := by unfold L; have := hs.ordered₂; omega
  have hden : 0 < L a b+c := by have := hs.ordered₂; omega
  have hRpos := (expected_pos_lt_product hs).1
  have hR : r = (a*b*c ⌈/⌉ (L a b+c)) := by unfold r expected; rw [hDen]
  have hbelow : (L a b+c)*(r-1) < a*b*c := by
    by_contra! hh
    have hle := (ceilDiv_le_iff_le_mul hden).mpr hh
    rw [← hR] at hle
    change 0 < r at hRpos
    omega
  have hDim : r+E = a*b := by
    have hr := (expected_pos_lt_product hs).2
    have hD : E=a*b-r := rfl
    change r < a*b at hr
    omega
  have hRcast : (r:ℚ) = (a:ℚ)*b-E := by
    have hcast : (r:ℚ)+E=(a:ℚ)*b := by exact_mod_cast hDim
    linarith
  have hbcast : ((L a b:ℚ)+c)*((r:ℚ)-1) < (a:ℚ)*b*c := by
    have hh : ((L a b:ℚ)+c)*((r-1:ℕ):ℚ) < (a:ℚ)*b*c := by exact_mod_cast hbelow
    rwa [Nat.cast_sub (show 1≤r from hRpos),Nat.cast_one] at hh
  have hCrit' : ((a:ℚ)*b-E-1)*((a:ℚ)+b-2) < (c:ℚ)*((E:ℚ)+1) := by
    rw [← hLq]
    rw [hRcast] at hbcast
    nlinarith only [hbcast]
  have hEc : E < c := by
    exact_mod_cast (higher_sqrt_forces_proper_support1015 a b E c hbq habq hEq hQq hCrit')
  have hkq : 4*(b:ℚ) ≤ (k:ℚ)^2 := by exact_mod_cast hklo
  have hfq : (f:ℚ) = E-(L a b:ℚ) := Nat.cast_sub hEpos.le
  have hGap' : (a:ℚ)+b-2 < ((E:ℚ)-((a:ℚ)+b-2))^2-2*((E:ℚ)-((a:ℚ)+b-2)) := by
    rw [← hLq,← hfq]
    exact hGap
  have hOpp := higher_sqrt_static_formula4_excluded1031 a b E c k
    hbq habq hEq hQq hCrit' hkq (by positivity) hGap'
  dsimp only at hOpp
  rw [← hLq,← hfq] at hOpp
  exact higher_actual_t0_grid1759 hs hka hbB hCoreA hkT hCap hE2 hE3
    (hL.symm ▸ hRoom) hEpos hEbound hEc hOpp

#print axioms higher_actual_wide_sqrt_grid1759
end RectangularH3.LowDeficit
