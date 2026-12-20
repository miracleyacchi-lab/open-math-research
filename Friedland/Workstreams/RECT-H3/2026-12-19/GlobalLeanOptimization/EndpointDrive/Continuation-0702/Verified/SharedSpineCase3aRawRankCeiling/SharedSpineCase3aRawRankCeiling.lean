import SharedSpineSchubertRawPairRankGuard

namespace RectangularH3.SharedSpine
open Matrix Module

/-- The bound needed when pulling back the literal fixed-P reference: it is
valid in the original affine parameters, including where a marked arm is zero. -/
theorem case3a_raw_rank_ceiling {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) :
    (rawPairNormalConstraint x y s).rank ≤ r + (a-1) + (b-1) := by
  classical
  let A := rawPairNormalConstraint x y s
  by_cases hx : ∃ i, x s i ≠ 0
  · by_cases hy : ∃ j, y s j ≠ 0
    · obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      exact rawPairNormalConstraint_rank_le x y s i j hi hj
    · have hy0 (j : Fin b) : y s j = 0 := by
        by_contra hj
        exact hy ⟨j,hj⟩
      let f : Fin r ⊕ Fin b → (Fin a × Fin b → ℂ) :=
        fun i => A.row (i.elim Sum.inl (fun j => Sum.inr (Sum.inr j)))
      let W := Submodule.span ℂ (Set.range f)
      have hs : Submodule.span ℂ (Set.range A.row) ≤ W := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        rcases i with i | (i | i)
        · exact Submodule.subset_span (Set.mem_range_self (Sum.inl i : Fin r ⊕ Fin b))
        · have h : A.row (Sum.inr (Sum.inl i)) = 0 := by
            ext j
            simp [A, Matrix.row,rawPairNormalConstraint,hy0]
          rw [h]
          exact W.zero_mem
        · exact Submodule.subset_span (Set.mem_range_self (Sum.inr i : Fin r ⊕ Fin b))
      have hw : finrank ℂ W ≤ r+b := by
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_card]
        simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_range_le f
      change A.rank ≤ _
      rw [Matrix.rank_eq_finrank_span_row]
      exact ((Submodule.finrank_mono hs).trans hw).trans (by omega)
  · have hx0 (i : Fin a) : x s i = 0 := by
      by_contra hi
      exact hx ⟨i,hi⟩
    let f : Fin r ⊕ Fin a → (Fin a × Fin b → ℂ) :=
      fun i => A.row (i.elim Sum.inl (fun j => Sum.inr (Sum.inl j)))
    let W := Submodule.span ℂ (Set.range f)
    have hs : Submodule.span ℂ (Set.range A.row) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rcases i with i | (i | i)
      · exact Submodule.subset_span (Set.mem_range_self (Sum.inl i : Fin r ⊕ Fin a))
      · exact Submodule.subset_span (Set.mem_range_self (Sum.inr i : Fin r ⊕ Fin a))
      · have h : A.row (Sum.inr (Sum.inr i)) = 0 := by
          ext j
          simp [A, Matrix.row,rawPairNormalConstraint,hx0]
        rw [h]
        exact W.zero_mem
    have hw : finrank ℂ W ≤ r+a := by
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_card]
      simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_range_le f
    change A.rank ≤ _
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((Submodule.finrank_mono hs).trans hw).trans (by omega)

#print axioms case3a_raw_rank_ceiling
end RectangularH3.SharedSpine
