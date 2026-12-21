import D8LinkedDirectOwner2018
import OddSecondOverlap1000

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

theorem direct_subset2232 {S T R A B : Type*} [Fintype S] [Fintype T] [Fintype R] [Fintype A] [Fintype B]
    {s : S → R} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) (e : T ↪ S) : Direct (s ∘ e) x y := by
  classical
  intro F hF hsum t
  let G (i : S) : B → A → ℂ :=
    if h : i ∈ Set.range e then F (Classical.choose h) else 0
  have hG (i : T) : G (e i) = F i := by
    let he : e i ∈ Set.range e := ⟨i, rfl⟩
    have hc : Classical.choose he = i := e.injective (Classical.choose_spec he)
    simp only [G, dif_pos he, hc]
  have hh (i : S) : Ann x y (s i) (G i) := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨u,rfl⟩ := hi
      rw [hG]
      exact hF u
    · rw [show G i = 0 from by exact dif_neg hi]
      exact ann_zero x y (s i)
  have hz (b : B) (a : A) : ∑ i, G i b a = 0 := by
    rw [← hsum b a]
    apply Eq.symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      exact congrFun (congrFun (show G i = 0 from dif_neg hi) b) a
    · intro t
      exact congrFun (congrFun (hG t).symm b) a
  exact (hG t).symm.trans (h G hh hz (e t))

theorem single_gale_of_direct2232 {S R A B : Type*} [Fintype S] [Fintype R] [Fintype A] [Fintype B]
    {s : S → R} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) : GaleDirect s (fun (_ : Unit) _ => 1) x y := by
  intro F hF hsum
  apply h F hF
  intro b a
  simpa only [one_mul] using hsum () b a

#print axioms direct_subset2232
#print axioms single_gale_of_direct2232
end RectangularH3.D8Representative
