import SecondReserveTrunc91
import Mathlib.Algebra.Polynomial.BigOperators

namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem nodes_degree91 (I : Finset K) : (nodesPoly I).natDegree ≤ I.card := by
  classical
  calc
    _ ≤ ∑ i ∈ I, (X - C i : K[X]).natDegree := Polynomial.natDegree_prod_le _ _
    _ = I.card := by simp

theorem replace_degree91 (I : Finset K) {u r : K} (hu : u∈I) :
    (nodesPoly (insert r (I.erase u))).natDegree ≤ I.card := by
  refine (nodes_degree91 _).trans ?_
  have hc := Finset.card_insert_le (s:=I.erase u) (a:=r)
  rw [Finset.card_erase_of_mem hu] at hc
  have hp : 0<I.card := Finset.card_pos.mpr ⟨u,hu⟩
  omega

theorem extra_degrees91 (I J : Finset K) {u r : K} (hu : u∈I ∪ J) :
    (extraLeft91 I u r).natDegree ≤ I.card ∧ (extraRight91 I J u r).natDegree ≤ J.card := by
  by_cases h : u∈I
  · rw [extraLeft91,extraRight91,if_pos h,if_pos h]
    exact ⟨replace_degree91 I h,nodes_degree91 J⟩
  · rw [extraLeft91,extraRight91,if_neg h,if_neg h]
    exact ⟨nodes_degree91 I,replace_degree91 J ((Finset.mem_union.mp hu).resolve_left h)⟩

#print axioms extra_degrees91
end RectangularH3.SecondReserve90
