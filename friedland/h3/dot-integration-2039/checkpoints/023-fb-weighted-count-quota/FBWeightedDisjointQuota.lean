import FBWeightedRowBalance
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace RectangularH3.DotFBWeighted
open scoped BigOperators
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem indicator_card (S : Finset J) [DecidableEq J] :
    (∑ t : J, if t ∈ S then (1:ℕ) else 0) = S.card := by
  classical
  rw [← Finset.sum_filter]
  simp

/-- The same genuine row permutation is applied to both disjoint label sets.
Their individual cardinalities and disjointness, not merely the weighted totals,
are preserved. The conclusion is the exact AppendixR column quota. -/
theorem disjoint_quota [DecidableEq J] (U V : I → Finset J) (d j : ℕ) (hd : 1 ≤ d)
    (hJ : 1 ≤ Fintype.card J) (dis : ∀ i, Disjoint (U i) (V i))
    (budget : Fintype.card J * (d*j) + (Fintype.card J-1)*(d-1) ≤
      ∑ i, ((U i).card + d*(V i).card)) :
    ∃ U' V' : I → Finset J,
      (∀ i, (U' i).card=(U i).card) ∧
      (∀ i, (V' i).card=(V i).card) ∧
      (∀ i, Disjoint (U' i) (V' i)) ∧
      (∀ t, d*(j-(univ.filter fun i => t∈V' i).card) ≤ (univ.filter fun i => t∈U' i).card) := by
  classical
  let w : I → J → ℕ := fun i t => (if t∈U i then 1 else 0) + d*(if t∈V i then 1 else 0)
  have hmax : ∀ i t, w i t ≤ d := by
    intro i t
    have hdis := Finset.disjoint_left.mp (dis i)
    by_cases hu : t∈U i
    · have hv : t∉V i := fun hv => hdis hu hv
      simp [w, hu, hv, hd]
    · by_cases hv : t∈V i <;> simp [w,hu,hv]
  have htotal : (∑ i, ∑ t, w i t) = ∑ i, ((U i).card + d*(V i).card) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, indicator_card]
  obtain ⟨p,hp⟩ := exists_floor w d (d*j) hd hJ hmax (show _ ≤ ∑ i, ∑ t, w i t by rw [htotal]; exact budget)
  let pre (S : I → Finset J) (i : I) : Finset J := univ.filter fun t => p i t ∈ S i
  have hc (S : I → Finset J) (i : I) : (pre S i).card=(S i).card := by
    apply Finset.card_bij (fun t _ => p i t)
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · intro t _ z _ eq
      exact (p i).injective eq
    · intro t ht
      refine ⟨(p i).symm t, ?_, (p i).apply_symm_apply t⟩
      simp [pre,ht]
  refine ⟨pre U, pre V, hc U, hc V, ?_, ?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro t hu hv
    exact Finset.disjoint_left.mp (dis i) (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  · intro t
    have heq : (∑ i, w i (p i t)) =
       (univ.filter fun i => t∈pre U i).card + d*(univ.filter fun i => t∈pre V i).card := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hU : (∑ i, if p i t∈U i then (1:ℕ) else 0) = (univ.filter fun i=>t∈pre U i).card := by
        rw [← Finset.sum_filter]
        simp [pre]
      have hV : (∑ i, if p i t∈V i then (1:ℕ) else 0) = (univ.filter fun i=>t∈pre V i).card := by
        rw [← Finset.sum_filter]
        simp [pre]
      rw [hU,hV]
    have h := hp t
    rw [heq] at h
    let cV := (univ.filter fun i => t∈pre V i).card
    let cU := (univ.filter fun i => t∈pre U i).card
    change d*j ≤ cU+d*cV at h
    change d*(j-cV) ≤ cU
    by_cases vj : j ≤ cV
    · simp [Nat.sub_eq_zero_of_le vj]
    · have hv : cV ≤ j := by omega
      have hsplit : d*(j-cV)+d*cV=d*j := by rw [← Nat.mul_add,Nat.sub_add_cancel hv]
      omega

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.disjoint_quota
