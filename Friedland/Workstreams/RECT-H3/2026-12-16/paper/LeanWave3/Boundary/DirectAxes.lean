import NodalWitness

/-! Exchanging the two factors and reindexing coordinates preserve all
genuine normal-space equations and their direct-sum condition. -/
namespace RectangularH3.Packing
open Nodal

variable {R A B A' B' T : Type*}
  [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype T]

omit [Fintype A'] [Fintype B'] [Fintype T] in
theorem ann_swap {x : R → A → ℂ} {y : R → B → ℂ} {t : R} {F : B → A → ℂ}
    (h : Ann x y t F) : Ann y x t (fun i j => F j i) := by
  obtain ⟨hr,ha,hb⟩ := h
  refine ⟨?_,hb,ha⟩
  intro q
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hq := hr q
  simp_rw [Finset.mul_sum] at hq
  refine Eq.trans ?_ hq
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

omit [Fintype A'] [Fintype B'] in
theorem direct_swap {x : R → A → ℂ} {y : R → B → ℂ} {s : T → R}
    (h : Direct s x y) : Direct s y x := by
  intro F hF hsum t
  have hG := h (fun p j i => F p i j) (fun p => ann_swap (hF p))
    (fun j i => hsum i j) t
  funext i j
  exact congrFun (congrFun hG j) i

omit [Fintype T] in
theorem ann_relabel (e : A' ≃ A) (f : B' ≃ B)
    {x : R → A → ℂ} {y : R → B → ℂ} {t : R} {F : B' → A' → ℂ}
    (h : Ann (fun p => x p ∘ e) (fun p => y p ∘ f) t F) :
    Ann x y t (fun j i => F (f.symm j) (e.symm i)) := by
  obtain ⟨hr,ha,hb⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro p
    have ht := hr p
    rw [← (f.sum_comp (fun j => y p j * ∑ i, x p i * F (f.symm j) (e.symm i)))]
    have he (j : B') :
        (∑ i : A, x p i * F j (e.symm i)) = ∑ i : A', x p (e i) * F j i := by
      simpa only [Equiv.symm_apply_apply] using
        (e.sum_comp (fun i : A => x p i * F j (e.symm i))).symm
    simp_rw [Equiv.symm_apply_apply,he]
    exact ht
  · intro i
    rw [← (f.sum_comp (fun j => y t j * F (f.symm j) (e.symm i)))]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using ha (e.symm i)
  · intro j
    rw [← (e.sum_comp (fun i => x t i * F (f.symm j) (e.symm i)))]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hb (f.symm j)

theorem direct_relabel (e : A' ≃ A) (f : B' ≃ B)
    {x : R → A → ℂ} {y : R → B → ℂ} {s : T → R} (h : Direct s x y) :
    Direct s (fun p => x p ∘ e) (fun p => y p ∘ f) := by
  intro F hF hsum t
  have hG := h (fun p j i => F p (f.symm j) (e.symm i))
    (fun p => ann_relabel e f (hF p)) (fun j i => hsum _ _) t
  funext j i
  simpa using congrFun (congrFun hG (f j)) (e i)

#print axioms direct_swap
#print axioms direct_relabel
end RectangularH3.Packing
