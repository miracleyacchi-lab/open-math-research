import SharedSpineSchubertRawPairPivot
import Mathlib.Tactic.Abel

namespace RectangularH3.SharedSpine
open Matrix Module
/-- Uniform rank guard on the true raw pair-normal constraints: the two pivot
arms are redundant at every mark where the marked x/y pivots survive. -/
theorem rawPairNormalConstraint_rank_le
    {K : Type} [Field K] {a b R : ℕ}
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K) (s : Fin R)
    (p : Fin a) (q : Fin b) (hx : x s p ≠ 0) (hy : y s q ≠ 0) :
    (rawPairNormalConstraint x y s).rank ≤ R + (a-1) + (b-1) := by
  classical
  let A := rawPairNormalConstraint x y s
  let T := Fin R ⊕ ({i : Fin a // i ≠ p} ⊕ {j : Fin b // j ≠ q})
  let f : T → (Fin a × Fin b → K) := fun l =>
    A.row (l.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inl i.val))
      (fun j => Sum.inr (Sum.inr j.val))))
  let W := Submodule.span K (Set.range f)
  have hrad (j : Fin R) : A.row (Sum.inl j) ∈ W :=
    Submodule.subset_span (Set.mem_range_self (Sum.inl j : T))
  have hleft (i : Fin a) (hi : i ≠ p) : A.row (Sum.inr (Sum.inl i)) ∈ W :=
    Submodule.subset_span (Set.mem_range_self (Sum.inr (Sum.inl ⟨i,hi⟩) : T))
  have hright (j : Fin b) (hj : j ≠ q) : A.row (Sum.inr (Sum.inr j)) ∈ W :=
    Submodule.subset_span (Set.mem_range_self (Sum.inr (Sum.inr ⟨j,hj⟩) : T))
  have hxsum : ∑ i, x s i • A.row (Sum.inr (Sum.inl i)) = A.row (Sum.inl s) := by
    funext t
    rw [Finset.sum_apply, Finset.sum_eq_single t.1
      (fun i _ hi => by simp [A, Matrix.row,rawPairNormalConstraint,Ne.symm hi])
      (fun hi => (hi (Finset.mem_univ _)).elim)]
    simp [A, Matrix.row,rawPairNormalConstraint]
  have hysum : ∑ j, y s j • A.row (Sum.inr (Sum.inr j)) = A.row (Sum.inl s) := by
    funext t
    rw [Finset.sum_apply, Finset.sum_eq_single t.2
      (fun j _ hj => by simp [A, Matrix.row,rawPairNormalConstraint,Ne.symm hj])
      (fun hj => (hj (Finset.mem_univ _)).elim)]
    simp [A, Matrix.row,rawPairNormalConstraint,mul_comm]
  have hxdel : x s p • A.row (Sum.inr (Sum.inl p)) =
      A.row (Sum.inl s) - ∑ i ∈ Finset.univ.erase p, x s i • A.row (Sum.inr (Sum.inl i)) := by
    rw [← hxsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    abel
  have hydel : y s q • A.row (Sum.inr (Sum.inr q)) =
      A.row (Sum.inl s) - ∑ j ∈ Finset.univ.erase q, y s j • A.row (Sum.inr (Sum.inr j)) := by
    rw [← hysum, ← Finset.sum_erase_add _ _ (Finset.mem_univ q)]
    abel
  have hxp : A.row (Sum.inr (Sum.inl p)) ∈ W := by
    apply (W.smul_mem_iff hx).mp
    rw [hxdel]
    exact W.sub_mem (hrad s) (W.sum_mem fun i hi => W.smul_mem _ (hleft i (Finset.ne_of_mem_erase hi)))
  have hyq : A.row (Sum.inr (Sum.inr q)) ∈ W := by
    apply (W.smul_mem_iff hy).mp
    rw [hydel]
    exact W.sub_mem (hrad s) (W.sum_mem fun j hj => W.smul_mem _ (hright j (Finset.ne_of_mem_erase hj)))
  have hall : Submodule.span K (Set.range A.row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro - ⟨l,rfl⟩
    rcases l with j | i | j
    · exact hrad j
    · rcases eq_or_ne i p with rfl | hi
      · exact hxp
      · exact hleft i hi
    · rcases eq_or_ne j q with rfl | hj
      · exact hyq
      · exact hright j hj
  have hw : finrank K W ≤ Fintype.card T := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le f
  change A.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_row]
  have hT : Fintype.card T = R + (a-1) + (b-1) := by
    simp [T,Fintype.card_subtype_compl,Nat.add_assoc]
  exact (Submodule.finrank_mono hall).trans (hT ▸ hw)
#print axioms rawPairNormalConstraint_rank_le
end RectangularH3.SharedSpine
