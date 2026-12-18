import ElevenScalarInterpolation

namespace RectangularH3.ElevenCore
open scoped BigOperators
open Polynomial

noncomputable def rootFactor {J : Type*} (s : Finset J) (z : J → ℂ) :
    Polynomial ℂ := ∏ j ∈ s, (X - C (z j))

theorem rootFactor_eval {J : Type*} (s : Finset J) (z : J → ℂ) (v : ℂ) :
    (rootFactor s z).eval v = ∏ j ∈ s, (v - z j) := by
  classical
  simp [rootFactor, Polynomial.eval_prod]

theorem rootFactor_zero_iff {J : Type*} [DecidableEq J]
    (s : Finset J) (z : J → ℂ) (hz : Function.Injective z) (j : J) :
    (rootFactor s z).eval (z j) = 0 ↔ j ∈ s := by
  rw [rootFactor_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    have h := hz (sub_eq_zero.mp he)
    simpa [h] using hi
  · intro hj
    exact ⟨j,hj,sub_self _⟩

noncomputable def swapLeft (z : Fin 13 → ℂ) (I : Finset (Fin 13))
    (i j : Fin 13) := rootFactor (insert j (I.erase i)) z

noncomputable def swapRight (z : Fin 13 → ℂ) (J : Finset (Fin 13))
    (i j : Fin 13) := rootFactor (insert i (J.erase j)) z

theorem swapped_product_vanishes
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (I J : Finset (Fin 13)) (hcover : I ∪ J = Finset.univ)
    (i j : Fin 13) (hi : i ∈ I) (hj : j ∈ J) (l : Fin 13) :
    (swapLeft z I i j).eval (z l) * (swapRight z J i j).eval (z l) = 0 := by
  apply mul_eq_zero.mpr
  rw [swapLeft,swapRight,rootFactor_zero_iff _ z hz,
    rootFactor_zero_iff _ z hz]
  have hl : l ∈ I ∪ J := by rw [hcover]; simp
  by_cases hli : l = i
  · right; simp [hli]
  by_cases hlj : l = j
  · left; simp [hlj]
  simpa [Finset.mem_union,Finset.mem_insert,Finset.mem_erase,hli,hlj] using hl

theorem swapped_cross_separation
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (I J : Finset (Fin 13)) (hd : Disjoint I J)
    (i j u v : Fin 13) (hi : i ∈ I) (hj : j ∈ J)
    (hu : u ∈ I) (hv : v ∈ J) :
    (swapLeft z I i j).eval (z u) * (swapRight z J i j).eval (z v) ≠ 0
      ↔ u = i ∧ v = j := by
  have huj : u ≠ j := by
    intro h; subst u
    exact Finset.disjoint_left.mp hd hu hj
  have hvi : v ≠ i := by
    intro h; subst v
    exact Finset.disjoint_left.mp hd hi hv
  rw [mul_ne_zero_iff]
  simp [swapLeft,swapRight,rootFactor_zero_iff _ z hz,
    Finset.mem_insert,Finset.mem_erase,hu,hv,huj,hvi]

#print axioms swapped_cross_separation
end RectangularH3.ElevenCore
