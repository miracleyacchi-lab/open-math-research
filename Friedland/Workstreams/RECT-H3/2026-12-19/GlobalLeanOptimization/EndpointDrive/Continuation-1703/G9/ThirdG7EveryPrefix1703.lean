import ThirdG7OriginalStepInput1703
import ThirdG7OrderedDonor1522

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T]

/-- Every original prefix simultaneously admits an invertible stacked pivot
on its actual earlier selected centres. The pairing equation used here is
the original x·My after rank-pivot readback, not an independent donor sample. -/
theorem g7_every_original_prefix_pivot (M : Matrix I J K)
    (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (sel : T → Prop) [DecidablePred sel]
    (U : T → I → K) (V : T → J → K)
    (hd : ∀ j, dotProduct (U j) (M *ᵥ V j) = 0)
    (hc : ∀ i j, i < j → sel i →
        dotProduct (U i) (M *ᵥ V j) = 0 ∧ dotProduct (U j) (M *ᵥ V i) = 0) :
    ∀ j,
      let L : Matrix P (EarlierChosen sel j) K :=
        fun i a => donorFirstCoords M c (U a.val) i
      let R : Matrix (EarlierChosen sel j) P K :=
        fun b i => donorSecondCoords M r c (V b.val) i
      ∃ (u : Fin L.rank ↪ P) (v : Fin L.rank ↪ EarlierChosen sel j)
        (s : Fin R.rank ↪ EarlierChosen sel j) (t : Fin R.rank ↪ P)
        (rr : Fin (L.rank + R.rank) → Fin L.rank ⊕ Fin R.rank)
        (cc : Fin (L.rank + R.rank) ↪ P),
        Function.Injective rr ∧ (L.submatrix u v).det ≠ 0 ∧
        (R.submatrix s t).det ≠ 0 ∧
        ((g7StackRows (R.submatrix s id) u).submatrix rr cc).det ≠ 0 ∧
        Nonempty ({x : P → K // R *ᵥ x = 0 ∧ x ∘ u = 0} ≃
          ({j // j ∉ Set.range cc} → K)) := by
  classical
  intro j
  dsimp only
  let L : Matrix P (EarlierChosen sel j) K :=
    fun i a => donorFirstCoords M c (U a.val) i
  let R : Matrix (EarlierChosen sel j) P K :=
    fun b i => donorSecondCoords M r c (V b.val) i
  have hR : R * L = 0 := by
    ext b a
    change dotProduct (donorSecondCoords M r c (V b.val))
      (donorFirstCoords M c (U a.val)) = 0
    rw [dotProduct_comm, ← donor_coords_literal_eval M r c hr hp]
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (hc _ _ h a.property.2).1
    · rw [h]
      exact hd _
    · exact (hc _ _ h b.property.2).2
  obtain ⟨u,v,s,t,hu,hv,_,_,rr,cc,hrr,hpiv,hChart⟩ :=
    g7_original_centre_step_input L R hR
  exact ⟨u,v,s,t,rr,cc,hrr,hu,hv,hpiv,hChart⟩

#print axioms g7_every_original_prefix_pivot
end RectangularH3.ThirdG9
