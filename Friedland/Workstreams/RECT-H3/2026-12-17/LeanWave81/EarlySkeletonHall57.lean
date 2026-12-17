import Mathlib.Combinatorics.Hall.Finite

namespace RectangularH3.EarlyTransport46

noncomputable def missedRows {I J : Type*} [Fintype I]
    (G : I → Finset J) (j : J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => j ∉ G i

/-- The small subsets have enough neighbours from even one row. The large
subsets meet every column. The output remembers actual edge membership. -/
theorem skeleton_hall {I J : Type*} [Fintype I] [Fintype J]
    (G : I → Finset J) (d : ℕ)
    (size : Fintype.card I ≤ Fintype.card J)
    (row : ∀ i, d ≤ (G i).card)
    (col : ∀ j, (missedRows G j).card ≤ d) :
    ∃ f : I ↪ J, ∀ i, f i ∈ G i := by
  classical
  have hall (S : Finset I) : S.card ≤ (S.biUnion G).card := by
    by_cases hs : S.card ≤ d
    · by_cases h₀ : S = ∅
      · simp [h₀]
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h₀
      have inc : G i ⊆ S.biUnion G := by
        intro j hj
        exact Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
      exact hs.trans ((row i).trans (Finset.card_le_card inc))
    · have hfull : S.biUnion G = Finset.univ := by
        apply Finset.ext
        intro j
        simp only [Finset.mem_univ,iff_true]
        by_contra h
        have inc : S ⊆ missedRows G j := by
          intro i hi
          change i ∈ Finset.univ.filter (fun i => j ∉ G i)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,fun hj => h (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩
        exact hs ((Finset.card_le_card inc).trans (col j))
      rw [hfull]
      have hS : S.card ≤ Fintype.card I := by
        simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ S)
      simpa only [Finset.card_univ] using hS.trans size
  obtain ⟨f,hf,hG⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' G).mp hall
  exact ⟨⟨f,hf⟩,hG⟩

#print axioms skeleton_hall
end RectangularH3.EarlyTransport46
