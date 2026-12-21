import ThirdW2ActualG7Graph0134
import ThirdG7RankPath1759
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.ThirdG9.W2
open Matrix
open scoped BigOperators
variable {K A B C : Type*} [Field K] [Fintype A] [Fintype B] {s : ℕ}

noncomputable def greedyG7Mark (part : ℕ → C) (M : Matrix A B K)
    (X : Fin s → A → K) (i : Fin s) : Prop :=
  Mᵀ *ᵥ X i ∉ g7OriginalCentreSpan (K := K)
    (fun j : Fin s => part j.val=part i.val) (fun j => Mᵀ *ᵥ X j) i.val

/-- Actual W.2 rows at a right vertex have full rank even when
only a proper subset of the chronological marks are its neighbours.
The greedy test uses the literal original form and left vectors. -/
theorem g7_marked_right_rows_independent (part : ℕ → C) (sel : ℕ → Prop)
    (M : Matrix A B K) (X : Fin s → A → K) (j : Fin s) :
    LinearIndependent K
      (fun i : {i : Fin s // G7Edge part sel i j ∧ greedyG7Mark part M X i} =>
        Mᵀ *ᵥ X i.val) := by
  classical
  let f (i : Fin s) := Mᵀ *ᵥ X i
  let p (i : Fin s) := G7Edge part sel i j ∧ greedyG7Mark part M X i
  change LinearIndependent K (fun i : {i : Fin s // p i} => f i.val)
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card {i : Fin s // p i} =
    Module.finrank K (Submodule.span K (Set.range (fun i : {i : Fin s // p i} => f i.val)))
  rw [g7_terminal_rank_path_sum]
  have step (i : ℕ) (hi : i < s) :
      g7OriginalRankIncrement (K := K) p f i = if p ⟨i,hi⟩ then 1 else 0 := by
    unfold g7OriginalRankIncrement
    rw [dif_pos hi]
    by_cases hp : p ⟨i,hi⟩
    · have hle : g7OriginalCentreSpan (K := K) p f i ≤
          g7OriginalCentreSpan (K := K) (fun j' : Fin s => part j'.val=part i) f i := by
        apply Submodule.span_mono
        rintro _ ⟨z,rfl⟩
        exact ⟨⟨z.val,z.property.1,
          g7_edges_right_one_fibre part sel z.val ⟨i,hi⟩ j z.property.2.1 hp.1⟩,rfl⟩
      have hz : f ⟨i,hi⟩ ∉ g7OriginalCentreSpan (K := K) p f i := fun h => hp.2 (hle h)
      simp [hp,hz]
    · simp [hp]
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact (step i.val i.isLt).symm

/-- The exact `hR/hK` input for the right batch, from the physical
original G7 diagonal and star equations on one form and roster. -/
theorem g7_marked_right_actual_data (part : ℕ → C) (sel : ℕ → Prop)
    (M : Matrix A B K) (X : Fin s → A → K) (Y : Fin s → B → K)
    (hd : G7OriginalDiagonal M X Y) (hs : G7OriginalBlockStar M part sel X Y)
    (j : Fin s) :
    let P := {i : Fin s // G7Edge part sel i j ∧ greedyG7Mark part M X i}
    letI := Classical.propDecidable
    letI : Fintype P := inferInstance
    let N : Matrix P B K := Matrix.of fun i => Mᵀ *ᵥ X i.val
    N.rank = Fintype.card P ∧ N *ᵥ Y j = 0 := by
  classical
  dsimp only
  refine ⟨(g7_marked_right_rows_independent part sel M X j).rank_matrix,?_⟩
  funext i
  change dotProduct (Mᵀ *ᵥ X i.val) (Y j) = 0
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec]
  exact (g7_edge_equations_iff M part sel X Y).mpr ⟨hd,hs⟩ i.val j i.property.1

#print axioms g7_marked_right_rows_independent
#print axioms g7_marked_right_actual_data
end RectangularH3.ThirdG9.W2
