import EarlySkeletonHall57

namespace RectangularH3.EarlyTransport46
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def pairNeighbours (R : I → Finset J) (p : I ≃ I) (i : I) : Finset J := by
  classical
  exact Finset.univ \ (R i ∪ R (p i))

omit [Fintype I] in
theorem pair_neighbours_mem (R : I → Finset J) (p : I ≃ I) (i : I) (j : J) :
    j ∈ pairNeighbours R p i ↔ j ∉ R i ∧ j ∉ R (p i) := by
  classical
  simp only [pairNeighbours, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, not_or]

omit [Fintype I] in
theorem pair_row_four (R : I → Finset J) (p : I ≃ I)
    (wide : 8≤Fintype.card J) (row : ∀ i, (R i).card≤2) (i : I) :
    4≤(pairNeighbours R p i).card := by
  classical
  have hu := Finset.card_union_le (R i) (R (p i))
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (R i ∪ R (p i)))
  change (pairNeighbours R p i).card + (R i ∪ R (p i)).card = _ at hs
  rw [Finset.card_univ] at hs
  have h₁ := row i
  have h₂ := row (p i)
  omega

theorem pair_column_four (R : I → Finset J) (B : J → Finset I) (p : I ≃ I)
    (transpose : ∀ i j, j∈R i → i∈B j) (col : ∀ j, (B j).card≤2) (j : J) :
    (missedRows (pairNeighbours R p) j).card ≤ 4 := by
  classical
  have inc : missedRows (pairNeighbours R p) j ⊆ B j ∪ (B j).map p.symm.toEmbedding := by
    intro i hi
    change i∈Finset.univ.filter (fun i => j∉pairNeighbours R p i) at hi
    have hn := (Finset.mem_filter.mp hi).2
    by_cases h₁ : j∈R i
    · exact Finset.mem_union.mpr (.inl (transpose i j h₁))
    by_cases h₂ : j∈R (p i)
    · exact Finset.mem_union.mpr (.inr
        (Finset.mem_map.mpr ⟨p i,transpose (p i) j h₂,p.symm_apply_apply i⟩))
    exact (hn ((pair_neighbours_mem R p i j).mpr ⟨h₁,h₂⟩)).elim
  have hu := Finset.card_union_le (B j) ((B j).map p.symm.toEmbedding)
  rw [Finset.card_map] at hu
  have hb := col j
  exact (Finset.card_le_card inc).trans (hu.trans (by omega))

theorem pair_match_of_exclusions (R : I → Finset J) (B : J → Finset I) (p : I ≃ I)
    (size : Fintype.card I≤Fintype.card J) (wide : 8≤Fintype.card J)
    (row : ∀ i, (R i).card≤2) (col : ∀ j, (B j).card≤2)
    (transpose : ∀ i j, j∈R i → i∈B j) :
    ∃ f : I ↪ J, ∀ i, f i∉R i ∧ f i∉R (p i) := by
  obtain ⟨f,hf⟩ := skeleton_hall (pairNeighbours R p) 4 size
    (pair_row_four R p wide row) (pair_column_four R B p transpose col)
  exact ⟨f,fun i => (pair_neighbours_mem R p i _).mp (hf i)⟩

#print axioms pair_match_of_exclusions
end RectangularH3.EarlyTransport46
