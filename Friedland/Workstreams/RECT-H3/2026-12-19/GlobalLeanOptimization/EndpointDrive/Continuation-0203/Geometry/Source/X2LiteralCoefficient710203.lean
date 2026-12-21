import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Ring

/-! The original second coordinate of (69) under the quartic velocity
in V24 §8.40. The sum is over basic labels only, while the evaluation
t is allowed to be an extra slope. This fixes the diagonal derivative
as well as the off-diagonal divided difference. -/
namespace RectangularH3.X2
open scoped BigOperators

def quarticSpeed0203 {k : Type*} [Field k] (t : k) : k := t ^ 4 - t

noncomputable def quarticRatio0203 {k : Type*} [Field k] (x t : k) : k := by
  classical
  exact if x = t then 4 * t ^ 3 - 1 else (quarticSpeed0203 x - quarticSpeed0203 t) / (x - t)

theorem quartic_ratio_literal_0203 {k : Type*} [Field k] (x t : k) :
    quarticRatio0203 x t = (t ^ 3 - 1) + t ^ 2 * x + t * x ^ 2 + x ^ 3 := by
  classical
  unfold quarticRatio0203
  split
  · rename_i h
    subst x
    ring
  · rename_i h
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold quarticSpeed0203
    ring

theorem literal_receiver_coefficient_71_0203
    {k B V : Type*} [Field k] [Fintype B] [AddCommGroup V] [Module k V]
    (s w : B → k) (Y : B → V) (c : ℕ → V) (a' : ℕ) (t : k)
    (h0 : (∑ j, w j • Y j) = c a')
    (h1 : (∑ j, (w j * s j) • Y j) = c (a'-1))
    (h2 : (∑ j, (w j * s j ^ 2) • Y j) = c (a'-2))
    (h3 : (∑ j, (w j * s j ^ 3) • Y j) = c (a'-3)) :
    (∑ j, (w j * quarticRatio0203 (s j) t) • Y j) =
      (t ^ 3 - 1) • c a' + t ^ 2 • c (a'-1) + t • c (a'-2) + c (a'-3) := by
  calc
    _ = ∑ j, ((t ^ 3 - 1) • (w j • Y j) +
      t ^ 2 • ((w j * s j) • Y j) +
      t • ((w j * s j ^ 2) • Y j) + (w j * s j ^ 3) • Y j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [quartic_ratio_literal_0203, smul_smul, ← add_smul]
        congr 1
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, h0,h1,h2,h3]

#print axioms quartic_ratio_literal_0203
#print axioms literal_receiver_coefficient_71_0203
end RectangularH3.X2
