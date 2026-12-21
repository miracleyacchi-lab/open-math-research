import GaleBlocks
import OddSecondOverlap1000

namespace RectangularH3.Gale
open Nodal
open scoped BigOperators

/-- Drop owner columns and extend every candidate by zero in the original
relation. None of the row coefficients/conditions is changed. -/
theorem gale_subset2258 {S T I R A B : Type*} [Fintype S] [Fintype T] [Fintype I]
    [Fintype A] [Fintype B] {s : S → R} {M : I → S → ℂ} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : GaleDirect s M x y) (e : T ↪ S) :
    GaleDirect (s ∘ e) (fun i t => M i (e t)) x y := by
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
  have hz (r : I) (b : B) (a : A) : ∑ i, M r i * G i b a = 0 := by
    refine Eq.trans ?_ (hsum r b a)
    apply Eq.symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      rw [show G i = 0 from by exact dif_neg hi]
      exact mul_zero _
    · intro i
      rw [hG]
  exact (hG t).symm.trans (h G hh hz (e t))

/-- A label embedding may change by a permutation of the full pair
space. Local target matrices are not specialized to unrelated pair frames. -/
theorem move_gale_witness2258 {S J R A B : Type*}
    [Fintype S] [Fintype J] [Fintype R] [Fintype A] [Fintype B]
    (a b : S ↪ R) {L : J → S → ℂ} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : GaleDirect a L x y) :
    ∃ x' : R → A → ℂ, ∃ y' : R → B → ℂ, GaleDirect b L x' y' := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
  have he : π.symm ∘ (a : S → R) = b := by
    funext j
    exact π.symm_apply_eq.mpr (hπ j).symm
  refine ⟨fun p => x (π p), fun p => y (π p), ?_⟩
  simpa only [he, Equiv.refl_apply] using
    gale_relabel (Equiv.refl A) (Equiv.refl B) π h

#print axioms gale_subset2258
#print axioms move_gale_witness2258
end RectangularH3.Gale
