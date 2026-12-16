import CutParameter26
import Mathlib.Algebra.MvPolynomial.Eval

/-! Cost and descent of all coefficients of genuine chart products.
    Each cut can depend on every evaluation mark, and all cuts can
    share or repeat parameters. -/
namespace RectangularH3.FortyEight
open Algebra MvPolynomial Set Matrix
variable {K E A T : Type*} [CommRing K] [Field E] [Algebra K E] [Fintype T] [Fintype A]

noncomputable def polyForm26 {R : Type*} [CommRing R] (f : A → R) : MvPolynomial A R :=
  ∑ j, C (f j) * X j

theorem map_polyForm26 {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (f : A → R) : map φ (polyForm26 f) = polyForm26 (φ ∘ f) := by
  simp [polyForm26]

theorem chart_product_budget26 (q l : T → ℕ) (pivot : ∀ t, Fin (l t) ↪ Fin (q t))
    (Y : ∀ t, Matrix (Fin (q t)) (Fin (l t)) E)
    (hpiv : ∀ t, (Y t).submatrix (pivot t) id = 1)
    (parent : ∀ t, Fin (q t) → A → K) :
    ∃ (D : Finset E),
      D.card ≤ ∑ t, (q t - l t) * l t ∧
      ∃ p : (∀ t, Fin (l t)) → MvPolynomial A (Algebra.adjoin K (D : Set E)),
      ∀ j, map (algebraMap (Algebra.adjoin K (D : Set E)) E) (p j) =
        ∏ t, polyForm26 (fun a => ∑ s, Y t s (j t) * algebraMap K E (parent t s a)) := by
  classical
  choose d hd hc using fun t => cut_parameter26 (K := K) (pivot t) (Y t) (hpiv t)
  let D := Finset.univ.biUnion d
  have hD : D.card ≤ ∑ t, (q t-l t)*l t :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => hd t)
  have hy (t : T) (i : Fin (q t)) (j : Fin (l t)) :
      Y t i j ∈ Algebra.adjoin K (D : Set E) := by
    apply Algebra.adjoin_mono _ (hc t i j)
    exact fun u hu => Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hu⟩
  let F := Algebra.adjoin K (D : Set E)
  let Z (t : T) (i : Fin (q t)) (j : Fin (l t)) : F := ⟨Y t i j,hy t i j⟩
  refine ⟨D,hD,fun j => ∏ t, polyForm26 (fun a =>
    ∑ s, Z t s (j t) * algebraMap K F (parent t s a)),?_⟩
  intro j
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro t _
  rw [map_polyForm26]
  congr 1
  funext a
  rw [Function.comp_apply,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul]
  rfl

#print axioms chart_product_budget26
end RectangularH3.FortyEight
