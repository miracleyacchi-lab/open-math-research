import X2QuarticScaledRow0245
import Mathlib.Tactic.Abel

namespace RectangularH3.X2

/-- One step on the actual simultaneous-eigenvalue row. B,C,D are the
actual preceding coefficients (or zero), so this includes an ordinary
step, a link, and the extra link when a zero-length interval intervenes.
It asserts the recovery law, not that the whole conormal is zero. -/
theorem quartic_chain_origin_recover_0245
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ lam t : ℂ) (hτ : τ^3 = 1) (hLam : lam ≠ 0) (A B C D : V) :
    normalizedChainRow0245 τ lam t 0 A B C D = 0 ↔
      A = lam • (B + τ⁻¹ • C + ((τ^2)⁻¹ : ℂ) • D) := by
  rw [normalized_chain_row_origin_0245 τ lam t hτ hLam]
  let R := B + τ⁻¹ • C + ((τ^2)⁻¹ : ℂ) • D
  let α := -(lam⁻¹ : ℂ)
  have hα : α ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hLam)
  have halam : α * lam = -1 := by dsimp [α]; rw [neg_mul,inv_mul_cancel₀ hLam]
  have he : α • A + B + τ⁻¹ • C + ((τ^2)⁻¹ : ℂ) • D =
      α • (A - lam • R) := by
    rw [smul_sub,smul_smul,halam,neg_one_smul,sub_neg_eq_add]
    dsimp [R]
    abel
  change α • A+B+τ⁻¹ • C+((τ^2)⁻¹ : ℂ) • D = 0 ↔ A = lam • R
  rw [he]
  constructor
  · intro h
    have ht := congrArg ((α⁻¹ • ·) : V → V) h
    simpa [smul_smul,inv_mul_cancel₀ hα,sub_eq_zero] using ht
  · intro h
    rw [h,sub_self,smul_zero]

/-- No link unknown is lost when introducing the next start vector. -/
theorem quartic_chain_link_coordinates_0245
    {V : Type*} [AddCommGroup V] (T : V → V) (finish link start : V) :
    start = link + T finish ↔ link = start - T finish := by
  constructor
  · intro h
    rw [h,add_sub_cancel_right]
  · intro h
    rw [h,sub_add_cancel]

#print axioms quartic_chain_origin_recover_0245
#print axioms quartic_chain_link_coordinates_0245
end RectangularH3.X2
