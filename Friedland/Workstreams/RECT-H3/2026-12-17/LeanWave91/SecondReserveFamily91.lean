import SecondReserveTrunc91
import SecondReserveIndependent90

/-! Full independent family at the retained scalar node equations. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def originalRow91 (I J : Finset K) (x : K × K) : K :=
  (nodesPoly I).eval x.1 * (nodesPoly J).eval x.2

noncomputable def swappedRow91 (I J : Finset K) (p : ↥I × ↥J) (x : K × K) : K :=
  (leftSwap I p.1 p.2).eval x.1 * (rightSwap J p.1 p.2).eval x.2

noncomputable def addedRow91 (I J : Finset K) (r u : K) (x : K × K) : K :=
  (extraLeft91 I u r).eval x.1 * (extraRight91 I J u r).eval x.2

noncomputable def oldRows91 (I J : Finset K) : (Unit ⊕ (↥I × ↥J)) → K × K → K :=
  Sum.elim (fun _ => originalRow91 I J) (swappedRow91 I J)

theorem old_rows_independent91 (I J : Finset K) (hIJ : Disjoint I J)
    (r : K) (hr : r∉I ∪ J) : LinearIndependent K (oldRows91 I J) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff h
  have hgrid : (∑ i : ↥I × ↥J, coeff (.inr i) • gridRow90 I J i) = 0 := by
    funext p
    have hp := congrFun h ((p.1 : K),(p.2 : K))
    have hz : originalRow91 I J ((p.1 : K),(p.2 : K)) = 0 := by
      simp [originalRow91,(nodes_eval_zero I _).mpr p.1.property]
    simpa [Fintype.sum_sum_type,Finset.sum_apply,oldRows91,hz,swappedRow91,gridRow90] using hp
  have hs := Fintype.linearIndependent_iff.mp (literal_swap_independent90 I J hIJ) _ hgrid
  have he : originalRow91 I J (r,r) ≠ 0 := by
    apply mul_ne_zero
    · exact fun h => hr (Finset.mem_union_left _ ((nodes_eval_zero I r).mp h))
    · exact fun h => hr (Finset.mem_union_right _ ((nodes_eval_zero J r).mp h))
  have hh := congrFun h (r,r)
  have hleft : coeff (.inl ()) * originalRow91 I J (r,r) = 0 := by
    simpa [Fintype.sum_sum_type,Finset.sum_apply,oldRows91,hs] using hh
  rintro (⟨⟩|p)
  · exact (mul_eq_zero.mp hleft).resolve_right he
  · exact hs p

theorem old_rows_diagonal91 (I J : Finset K) (p : Unit ⊕ (↥I × ↥J))
    (t : K) (ht : t∈I ∪ J) : oldRows91 I J p (t,t) = 0 := by
  cases p with
  | inl _ =>
    rcases Finset.mem_union.mp ht with hi|hj
    · simp [oldRows91,originalRow91,(nodes_eval_zero I t).mpr hi]
    · simp [oldRows91,originalRow91,(nodes_eval_zero J t).mpr hj]
  | inr p => exact swaps_killed I J p.1 p.2 t ht

/-- The original product, the swaps, and one extra per omitted node are
independent on the retained system, without assuming the chosen marks move. -/
theorem truncated_rows_independent91 (I J R : Finset K) (hIJ : Disjoint I J)
    (r : K) (hr : r∉I ∪ J) :
    LinearIndependent K
      (Sum.elim (oldRows91 I J) (fun u : ↥((I ∪ J) \ R) => addedRow91 I J r u)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff h
  have hs (p : ↥((I ∪ J) \ R)) : coeff (.inr p) = 0 := by
    have ht := (Finset.mem_sdiff.mp p.property).1
    have hd := congrFun h ((p : K),(p : K))
    have ho (q) : oldRows91 I J q ((p : K),(p : K)) = 0 :=
      old_rows_diagonal91 I J q p ht
    have hsum : ∑ q : ↥((I ∪ J) \ R), coeff (.inr q) * addedRow91 I J r q ((p : K),(p : K)) = 0 := by
      simpa [Fintype.sum_sum_type,Finset.sum_apply,ho] using hd
    rw [Finset.sum_eq_single p] at hsum
    · refine (mul_eq_zero.mp hsum).resolve_right ?_
      exact (extra_detect91 I J hIJ r p p hr ht ht).2 rfl
    · intro q _ hq
      have hz : addedRow91 I J r q ((p : K),(p : K)) = 0 := by
        by_contra hn
        have he := (extra_detect91 I J hIJ r q p hr (Finset.mem_sdiff.mp q.property).1 ht).1 hn
        exact hq (Subtype.ext he.symm)
      rw [hz,mul_zero]
    · simp
  have hleft : (∑ q, coeff (.inl q) • oldRows91 I J q) = 0 := by
    simpa [Fintype.sum_sum_type,hs] using h
  intro q
  cases q with
  | inl q => exact Fintype.linearIndependent_iff.mp (old_rows_independent91 I J hIJ r hr) _ hleft q
  | inr q => exact hs q

#print axioms old_rows_independent91
#print axioms truncated_rows_independent91
end RectangularH3.SecondReserve90
