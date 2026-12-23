import ProjectedTangent
import Mathlib.Tactic.FieldSimp
namespace RectangularH3
open scoped BigOperators

/-- Literal coefficients of V24 (24)'s dependency among the original
A_i(e2), B_i(y_j), and C_j(z_i) tangent columns. Indices are original
labels, not an independent copy of each receiver. -/
noncomputable def evenDivisorDifferenceWeight1225 {r : ℕ}
    (t w : Fin r → ℂ) (i j : Fin r) : ℂ :=
  if j=i then 0 else w j/(t j-t i)

noncomputable def evenDivisorDependency1225 {a b c r : ℕ}
    (t w : Fin r → ℂ) (e2 : Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (i : Fin r) :
    ArmIndex a b c r → ℂ
  | (j,.inl u) => if j=i then w i*e2 u else 0
  | (j,.inr (.inl v)) =>
      if j=i then -(∑ l, evenDivisorDifferenceWeight1225 t w i l*y l v) else 0
  | (j,.inr (.inr k)) => evenDivisorDifferenceWeight1225 t w i j*z i k

/-- Literal matrix action for the V24 6.156 column combination, before
imposing any local-line or kernel condition. -/
theorem even_divisor_dependency_action1225 {a b c r : ℕ}
    (t w : Fin r → ℂ) (e2 : Fin a → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (i : Fin r)
    (u : Fin a) (v : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec
        (evenDivisorDependency1225 t w e2 y z i) (u,v,k) =
      (w i*e2 u*y i v +
        ∑ j, evenDivisorDifferenceWeight1225 t w i j *
          (x j u-x i u)*y j v)*z i k := by
  rw [tangentMatrix_action]
  simp only [evenDivisorDependency1225, Finset.sum_add_distrib]
  have h₁ : (∑ j : Fin r, (if j=i then w i*e2 u else 0)*(y j v*z j k)) =
      w i*e2 u*(y i v*z i k) := by simp [ite_mul]
  have h₂ : (∑ j : Fin r, x j u*((if j=i then
        -(∑ l, evenDivisorDifferenceWeight1225 t w i l*y l v) else 0)*z j k)) =
      x i u*(-(∑ l, evenDivisorDifferenceWeight1225 t w i l*y l v)*z i k) := by
    simp [ite_mul,mul_ite]
  rw [h₁,h₂]
  have h₃ : (∑ j : Fin r, x j u*(y j v*(evenDivisorDifferenceWeight1225 t w i j*z i k))) =
      (∑ j, evenDivisorDifferenceWeight1225 t w i j*x j u*y j v)*z i k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h₃]
  have h₄ : (∑ j : Fin r, evenDivisorDifferenceWeight1225 t w i j*(x j u-x i u)*y j v) =
      (∑ j, evenDivisorDifferenceWeight1225 t w i j*x j u*y j v) -
        x i u*(∑ j, evenDivisorDifferenceWeight1225 t w i j*y j v) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h₄]
  ring

/-- V24 equation (24): the original column dependency has zero constant
coefficient on ker Y and exactly the specified first coefficient, even for
weights supported on one group among the original full mark list. -/
theorem even_divisor_literal_first_coefficient1225 {a b c r : ℕ}
    (t w : Fin r → ℂ) (e1 e2 : Fin a → ℂ)
    (x p : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (i : Fin r)
    (hi : ∀ u, x i u=e1 u+t i*e2 u)
    (hx : ∀ j, w j≠0 → ∀ u, x j u=e1 u+t j*e2 u)
    (ht : ∀ j, j≠i → w j≠0 → t j≠t i)
    (hY : ∀ v, ∑ j, w j*y j v=0)
    (lam : ℂ) (u : Fin a) (v : Fin b) (k : Fin c) :
    (tangentMatrix (fun j u=>x j u+lam*p j u) y z).mulVec
        (evenDivisorDependency1225 t w e2 y z i) (u,v,k) =
      lam * ((∑ j, evenDivisorDifferenceWeight1225 t w i j *
          (p j u-p i u)*y j v)*z i k) := by
  rw [even_divisor_dependency_action1225]
  have hterm (j : Fin r) :
      evenDivisorDifferenceWeight1225 t w i j *
        ((x j u+lam*p j u)-(x i u+lam*p i u))*y j v =
      w j*e2 u*y j v - (if j=i then w i*e2 u*y i v else 0) +
        lam*(evenDivisorDifferenceWeight1225 t w i j*(p j u-p i u)*y j v) := by
    by_cases hji : j=i
    · subst j
      simp [evenDivisorDifferenceWeight1225]
    · by_cases hwj : w j=0
      · simp [evenDivisorDifferenceWeight1225,hji,hwj]
      · have hn : t j-t i≠0 := sub_ne_zero.mpr (ht j hji hwj)
        simp only [evenDivisorDifferenceWeight1225, if_neg hji, sub_zero]
        rw [hx j hwj u,hi u]
        field_simp [hn]
        ring
  rw [show (∑ j : Fin r, evenDivisorDifferenceWeight1225 t w i j*
        ((x j u+lam*p j u)-(x i u+lam*p i u))*y j v) =
      ∑ j : Fin r, (w j*e2 u*y j v -
      (if j=i then w i*e2 u*y i v else 0) +
        lam*(evenDivisorDifferenceWeight1225 t w i j*(p j u-p i u)*y j v)) from
        Finset.sum_congr rfl (fun j _=>hterm j)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hz : (∑ j : Fin r, w j*e2 u*y j v)=0 := by
    calc
      _ = e2 u*(∑ j, w j*y j v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hY v,mul_zero]
  rw [hz]
  simp
  ring

#print axioms even_divisor_dependency_action1225
#print axioms even_divisor_literal_first_coefficient1225
end RectangularH3
