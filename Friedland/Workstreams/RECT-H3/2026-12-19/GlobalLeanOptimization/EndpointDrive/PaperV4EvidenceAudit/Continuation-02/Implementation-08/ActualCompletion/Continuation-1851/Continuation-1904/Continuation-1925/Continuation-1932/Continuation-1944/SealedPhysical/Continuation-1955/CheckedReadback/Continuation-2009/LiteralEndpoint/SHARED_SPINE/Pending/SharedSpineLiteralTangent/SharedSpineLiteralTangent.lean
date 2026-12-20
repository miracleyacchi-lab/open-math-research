import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.SharedSpine.Literal
open scoped BigOperators

abbrev Pair (a b : ℕ) := Fin a → Fin b → ℂ
abbrev Triple (a b c : ℕ) := Fin a → Fin b → Fin c → ℂ

def radial {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) : Pair a b :=
  fun i j => x i * y j

/-- LIFTS.md's literal dR_i, before taking the radial quotient. -/
def pairD {a b : ℕ} (x u : Fin a → ℂ) (y v : Fin b → ℂ) : Pair a b :=
  fun i j => u i * y j + x i * v j

noncomputable def chartVelocity {a : ℕ} (x u : Fin a → ℂ) (p : Fin a) : Fin a → ℂ :=
  fun i => u i - (u p / x p)*x i

theorem chartVelocity_pivot {a : ℕ} (x u : Fin a → ℂ) (p : Fin a) (hx : x p ≠ 0) :
    chartVelocity x u p p = 0 := by
  dsimp only [chartVelocity]
  rw [div_mul_cancel₀ _ hx, sub_self]

theorem pairD_chart_add_radial {a b : ℕ} (x u : Fin a → ℂ) (y v : Fin b → ℂ)
    (p : Fin a) (q : Fin b) :
    pairD x u y v = pairD x (chartVelocity x u p) y (chartVelocity y v q) +
        (u p / x p + v q / y q) • radial x y := by
  funext i j
  change u i * y j + x i * v j =
    (chartVelocity x u p i * y j + x i * chartVelocity y v q j) +
    (u p / x p + v q / y q) * (x i*y j)
  dsimp only [chartVelocity]
  ring

def radialSpan {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) :
    Submodule ℂ (Pair a b) := Submodule.span ℂ (Set.range (fun s => radial (x s) (y s)))

/-- Literal equality of projective-chart and unrestricted projected pair
tangent images in the quotient by *the entire actual radial roster*. -/
theorem projected_pair_tangent_iff {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (p : Fin a) (q : Fin b)
    (hx : x s p ≠ 0) (hy : y s q ≠ 0)
    (w : Pair a b ⧸ radialSpan x y) :
    (∃ u v, (radialSpan x y).mkQ (pairD (x s) u (y s) v) = w) ↔
    (∃ u v, u p = 0 ∧ v q = 0 ∧
       (radialSpan x y).mkQ (pairD (x s) u (y s) v) = w) := by
  constructor
  · rintro ⟨u, v, hu⟩
    have hz : (radialSpan x y).mkQ (radial (x s) (y s)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨s,rfl⟩)
    rw [pairD_chart_add_radial (x s) u (y s) v p q, map_add, map_smul, hz,
      smul_zero, add_zero] at hu
    exact ⟨_, _, chartVelocity_pivot _ _ _ hx, chartVelocity_pivot _ _ _ hy, hu⟩
  · rintro ⟨u,v,_,_,h⟩
    exact ⟨u,v,h⟩

/-- The exact ambient action of LIFTS.md M on all three arms. -/
def sumD {a b c r : ℕ} (x u : Fin r → Fin a → ℂ) (y v : Fin r → Fin b → ℂ)
    (z w : Fin r → Fin c → ℂ) : Triple a b c :=
  fun i j k => ∑ s, (pairD (x s) (u s) (y s) (v s) i j * z s k +
    radial (x s) (y s) i j * w s k)

theorem sumD_chart_eq {a b c r : ℕ} (x u : Fin r → Fin a → ℂ)
    (y v : Fin r → Fin b → ℂ) (z w : Fin r → Fin c → ℂ)
    (p : Fin r → Fin a) (q : Fin r → Fin b) :
    sumD x u y v z w =
    sumD x (fun s => chartVelocity (x s) (u s) (p s)) y
      (fun s => chartVelocity (y s) (v s) (q s)) z
      (fun s k => w s k + (u s (p s)/x s (p s) + v s (q s)/y s (q s))*z s k) := by
  funext i j k
  unfold sumD
  apply Finset.sum_congr rfl
  intro s _
  simp only [pairD, chartVelocity, radial]
  ring

/-- In the actual full tangent action the zero-pivot projective
velocities lose no image: the same labels absorb both radial changes
into their own original third velocity. -/
theorem literal_full_tangent_image_iff {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin r → Fin a) (q : Fin r → Fin b)
    (hx : ∀ s, x s (p s) ≠ 0) (hy : ∀ s, y s (q s) ≠ 0) (T : Triple a b c) :
    (∃ u v w, sumD x u y v z w = T) ↔
    (∃ u v w, (∀ s, u s (p s) = 0) ∧ (∀ s, v s (q s) = 0) ∧
      sumD x u y v z w = T) := by
  constructor
  · rintro ⟨u,v,w,h⟩
    rw [sumD_chart_eq x u y v z w p q] at h
    exact ⟨_, _, _, fun s => chartVelocity_pivot _ _ _ (hx s),
      fun s => chartVelocity_pivot _ _ _ (hy s), h⟩
  · rintro ⟨u,v,w,_,_,h⟩
    exact ⟨u,v,w,h⟩

#print axioms projected_pair_tangent_iff
#print axioms literal_full_tangent_image_iff
end RectangularH3.SharedSpine.Literal
