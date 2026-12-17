import Mathlib.Algebra.Polynomial.Roots

/-! Actual node polynomials for the first scalar reserve basis test
of WIDTHFREE_SECOND §3.1. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def nodesPoly (s : Finset K) : K[X] :=
  ∏ u ∈ s, (X - C u)

omit [DecidableEq K] in
theorem nodes_eval (s : Finset K) (t : K) :
    (nodesPoly s).eval t = ∏ u ∈ s, (t-u) := by
  change (evalRingHom t) (nodesPoly s) = _
  simp only [nodesPoly,map_prod,Polynomial.coe_evalRingHom,eval_sub,eval_X,eval_C]

theorem nodes_eval_zero (s : Finset K) (t : K) :
    (nodesPoly s).eval t = 0 ↔ t∈s := by
  rw [nodes_eval]
  constructor
  · intro hz
    by_contra h
    exact (Finset.prod_ne_zero_iff.mpr (fun u hu => sub_ne_zero.mpr
      (fun he : t = u => h (by rw [he]; exact hu)))) hz
  · intro ht
    exact Finset.prod_eq_zero ht (sub_self t)

noncomputable def leftSwap (I : Finset K) (i j : K) : K[X] :=
  nodesPoly (insert j (I.erase i))

noncomputable def rightSwap (J : Finset K) (i j : K) : K[X] :=
  nodesPoly (insert i (J.erase j))

/-- All original equations are satisfied by the literal swapped factors. -/
theorem swaps_killed (I J : Finset K) (i j t : K) (ht : t∈I ∪ J) :
    (leftSwap I i j).eval t * (rightSwap J i j).eval t = 0 := by
  rw [Finset.mem_union] at ht
  rcases ht with hI|hJ
  · by_cases h : t=i
    · exact mul_eq_zero.mpr (Or.inr ((nodes_eval_zero _ _).mpr
        (Finset.mem_insert.mpr (Or.inl h))))
    · exact mul_eq_zero.mpr (Or.inl ((nodes_eval_zero _ _).mpr
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h,hI⟩)))))
  · by_cases h : t=j
    · exact mul_eq_zero.mpr (Or.inl ((nodes_eval_zero _ _).mpr
        (Finset.mem_insert.mpr (Or.inl h))))
    · exact mul_eq_zero.mpr (Or.inr ((nodes_eval_zero _ _).mpr
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h,hJ⟩)))))

/-- On the separate evaluation grid I×J, a swap is detected at its
own single cell; the actual factor evaluations there are nonzero. -/
theorem swap_grid (I J : Finset K) (hIJ : Disjoint I J)
    {i j u v : K} (hi : i∈I) (hj : j∈J) (hu : u∈I) (hv : v∈J) :
    (leftSwap I i j).eval u * (rightSwap J i j).eval v ≠ 0 ↔ u=i ∧ v=j := by
  have huj : u≠j := fun e => (Finset.disjoint_left.mp hIJ hu) (e.symm ▸ hj)
  have hvi : v≠i := fun e => (Finset.disjoint_left.mp hIJ hi) (e ▸ hv)
  rw [mul_ne_zero_iff]
  change (nodesPoly (insert j (I.erase i))).eval u ≠ 0 ∧
    (nodesPoly (insert i (J.erase j))).eval v ≠ 0 ↔ _
  simp [nodes_eval_zero,Finset.mem_insert,Finset.mem_erase,huj,hvi,hu,hv]

#print axioms nodes_eval_zero
#print axioms swaps_killed
#print axioms swap_grid
end RectangularH3.SecondReserve90
