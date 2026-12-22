import X2ActualHornerMoment0203
import Mathlib.Algebra.Ring.GeomSum

namespace RectangularH3.X2
open scoped BigOperators

def longPowerRatio1237 {k : Type*} [Field k] (u : ℕ) (s t : k) : k :=
  ∑ l ∈ Finset.range u, s ^ l * t ^ (u-1-l)

theorem long_power_ratio_read1237 {k : Type*} [Field k] [DecidableEq k] (u : ℕ) (s t : k) :
    longPowerRatio1237 u s t =
      if s = t then (u : k) * t ^ (u-1) else (s ^ u - t ^ u)/(s-t) := by
  classical
  unfold longPowerRatio1237
  split
  · rename_i h; subst s
    exact geom_sum₂_self _ _
  · rename_i h
    apply (eq_div_iff (sub_ne_zero.mpr h)).2
    exact geom_sum₂_mul _ _ _

/-- Use precisely the original basic knots in all divided differences of
§8.28/§8.38. The output is a polynomial at arbitrary t, including the
extra nonbasic slopes; no extra input knot is added to H₀. -/
theorem long_actual_horner_ratio1237
    {k B V : Type*} [Field k] [Fintype B] [AddCommGroup V] [Module k V]
    (s : B → k) (hs : Function.Injective s) :
    ∃ d : ℕ → k, ∃ W : Fin (Fintype.card B) → B → k,
      ∀ (a : Fin (Fintype.card B)), 0<a.val →
        (∑ j, W a j) = 0 ∧
        ∀ (u : ℕ), u-1≤a.val → ∀ (c : ℕ → V) (t : k),
          let Y := fun j : B => ∑ i : Fin (Fintype.card B),
            basicHorner0203 d (Fintype.card B) i (s j) • c i.val
          (∑ j : B, (W a j * longPowerRatio1237 u (s j) t) • Y j) =
            ∑ l ∈ Finset.range u, t ^ (u-1-l) • c (a.val-l) := by
  classical
  obtain ⟨d, W, h⟩ := actual_horner_moments_0203 (V:=V) s hs
  refine ⟨d,W,?_⟩
  intro a ha
  obtain ⟨hMass,hMom⟩ := h a ha
  refine ⟨hMass,?_⟩
  intro u hu c t Y
  calc
    _ = ∑ j : B, ∑ l ∈ Finset.range u,
        t ^ (u-1-l) • ((W a j * s j ^ l) • Y j) := by
      simp only [longPowerRatio1237, Finset.mul_sum, Finset.sum_smul, smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      ring
    _ = ∑ l ∈ Finset.range u, t ^ (u-1-l) •
        (∑ j : B, (W a j * s j ^ l) • Y j) := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [show (∑ j : B, (W a j * s j ^ l) • Y j) = c (a.val-l) from
        hMom c l (by have := Finset.mem_range.mp hl; omega)]

#print axioms long_power_ratio_read1237
#print axioms long_actual_horner_ratio1237
end RectangularH3.X2
