import SecondReserveFamily91

/-! The un-swapped product plus swaps at distinct roots has independent
factor lists, as required before putting the marks into diagonal position. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K L : Type*} [Field K] [DecidableEq K] [Fintype L]

noncomputable def markFactors92 (S : Finset K) (u : L ↪ ↥S) (v : L → K) : Unit ⊕ L → K[X] :=
  Sum.elim (fun _ => nodesPoly S) (fun i => nodesPoly (insert (v i) (S.erase (u i).val)))

theorem marked_factor_list92 (S : Finset K) (u : L ↪ ↥S) (v : L → K)
    (hv : ∀ i,v i∉S) (r : K) (hr : r∉S) :
    LinearIndependent K (markFactors92 S u v) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff h
  have hswap (i : L) : coeff (.inr i)=0 := by
    let z := (u i).val
    have hmain : (nodesPoly S).eval z = 0 := (nodes_eval_zero S z).2 (u i).property
    have ha := congrArg (eval z) h
    have ha' :
        (∑ j : L, coeff (.inr j) * (nodesPoly (insert (v j) (S.erase (u j).val))).eval z)=0 := by
      simpa [Fintype.sum_sum_type,markFactors92,eval_finsetSum,smul_eq_C_mul,eval_mul,eval_C,hmain] using ha
    rw [Finset.sum_eq_single i] at ha'
    · refine (mul_eq_zero.mp ha').resolve_right ?_
      intro hzero
      rcases Finset.mem_insert.mp ((nodes_eval_zero _ _).1 hzero) with he|he
      · exact hv i (he ▸ (u i).property)
      · exact (Finset.mem_erase.mp he).1 rfl
    · intro j _ hji
      have hz : z ∈ S.erase (u j).val := by
        refine Finset.mem_erase.mpr ⟨fun he => hji ((u.injective (Subtype.ext he)).symm),(u i).property⟩
      rw [(nodes_eval_zero _ _).2 (Finset.mem_insert_of_mem hz),mul_zero]
    · simp
  have hd := congrArg (eval r) h
  have hbase : coeff (.inl ()) * (nodesPoly S).eval r = 0 := by
    simpa [Fintype.sum_sum_type,markFactors92,hswap,smul_eq_C_mul,eval_mul,eval_C] using hd
  rintro (⟨⟩|p)
  · exact (mul_eq_zero.mp hbase).resolve_right (fun hz => hr ((nodes_eval_zero S r).1 hz))
  · exact hswap p

theorem diagonal_mark_lists92 (I J : Finset K) (hIJ : Disjoint I J)
    (u : L ↪ ↥I) (v : L ↪ ↥J) (r : K) (hr : r∉I∪J) :
    LinearIndependent K (markFactors92 I u (fun i => (v i).val)) ∧
      LinearIndependent K (markFactors92 J v (fun i => (u i).val)) := by
  constructor
  · apply marked_factor_list92
    · intro i hi
      exact (Finset.disjoint_left.mp hIJ hi) (v i).property
    · exact hr ∘ Finset.mem_union_left _
  · apply marked_factor_list92
    · intro i hi
      exact (Finset.disjoint_left.mp hIJ (u i).property) hi
    · exact hr ∘ Finset.mem_union_right _

#print axioms marked_factor_list92
#print axioms diagonal_mark_lists92
end RectangularH3.SecondReserve90
