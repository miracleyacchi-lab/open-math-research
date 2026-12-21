import ThirdG7ActualNextRoster2232

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe wP
variable {K I J : Type*} {P : Type wP} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] {s : ℕ}

/-- Only the currently selected old labels are used when choosing pivots
for the next donor block. Old raw coordinates outside that block are
returned unchanged, not replaced by their zero substitutes. Unlike the
global star step, the input cross test permits no relation between the
selected block and any unselected earlier donor. -/
theorem g7_actual_next_masked_block_roster
    (C : G7RawPathChart K I J s) (row : P ↪ I) (col : P ↪ J)
    (hN : IsUnit (C.N.submatrix row col).det)
    (sel : Fin (s+1) → Prop) [DecidablePred sel] :
    ∃ (T : Type wP) (_ : Fintype T) (Leg : T → G7OriginalRawLeg C),
      ∀ (M : Matrix I J K) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
        (z : Fin C.m → K) (hz : eval z C.D ≠ 0),
        let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
        C.N.map f = M →
        (∀ j : Fin s, f ∘ C.X j = X j.castSucc) →
        (∀ j : Fin s, f ∘ C.Y j = Y j.castSucc) →
        M.rank = Fintype.card P →
        (∀ i, dotProduct (X i) (M *ᵥ Y i) = 0) →
        (∀ i j, i < j → sel i → (sel j ∨ j = Fin.last s) →
          dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0) →
        ∃ t : T, G7OriginalLegRead C (Leg t) z hz (X (Fin.last s)) (Y (Fin.last s)) := by
  classical
  let C' : G7RawPathChart K I J s :=
    ⟨C.m,C.D,C.N,fun j => if sel j.castSucc then C.X j else 0,
      fun j => if sel j.castSucc then C.Y j else 0⟩
  obtain ⟨T,hT,legs,hLegs⟩ := g7_actual_next_raw_roster C' row col hN sel
  let Leg (t : T) : G7OriginalRawLeg C :=
    ⟨(legs t).m,(legs t).D,(legs t).G,(legs t).X,(legs t).Y⟩
  refine ⟨T,hT,Leg,?_⟩
  intro M X Y z hz
  dsimp only
  intro hM hX hY hr hd hs
  let keep : Fin (s+1) → Prop := fun j => sel j ∨ j = Fin.last s
  let Xm : Fin (s+1) → I → K := fun j => if keep j then X j else 0
  let Ym : Fin (s+1) → J → K := fun j => if keep j then Y j else 0
  let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
  have keepC (j : Fin s) : keep j.castSucc ↔ sel j.castSucc := by
    simp [keep,Fin.castSucc_ne_last]
  have hXm (j : Fin s) : f ∘ C'.X j = Xm j.castSucc := by
    change f ∘ (if sel j.castSucc then C.X j else 0) =
      (if keep j.castSucc then X j.castSucc else 0)
    by_cases h : sel j.castSucc
    · rw [if_pos h, if_pos ((keepC j).2 h)]
      exact hX j
    · rw [if_neg h, if_neg (mt (keepC j).1 h)]
      exact funext fun _ => map_zero f
  have hYm (j : Fin s) : f ∘ C'.Y j = Ym j.castSucc := by
    change f ∘ (if sel j.castSucc then C.Y j else 0) =
      (if keep j.castSucc then Y j.castSucc else 0)
    by_cases h : sel j.castSucc
    · rw [if_pos h, if_pos ((keepC j).2 h)]
      exact hY j
    · rw [if_neg h, if_neg (mt (keepC j).1 h)]
      exact funext fun _ => map_zero f
  have hdm (i : Fin (s+1)) : dotProduct (Xm i) (M *ᵥ Ym i) = 0 := by
    by_cases h : keep i
    · simpa only [Xm,Ym,if_pos h] using hd i
    · simp [Xm,Ym,h]
  have hsm (i j : Fin (s+1)) (hij : i<j) (hi : sel i) :
      dotProduct (Xm i) (M *ᵥ Ym j) = 0 ∧ dotProduct (Xm j) (M *ᵥ Ym i) = 0 := by
    have hi' : keep i := Or.inl hi
    by_cases hj : keep j
    · simpa only [Xm,Ym,if_pos hi',if_pos hj] using hs i j hij hi hj
    · simp [Xm,Ym,hj]
  obtain ⟨t,ht⟩ := hLegs M Xm Ym z hz hM hXm hYm hr hdm hsm
  have hj : keep (Fin.last s) := Or.inr rfl
  refine ⟨t,?_⟩
  change G7OriginalLegRead C' (legs t) z hz (X (Fin.last s)) (Y (Fin.last s))
  simpa only [Xm,Ym,if_pos hj] using ht

#print axioms g7_actual_next_masked_block_roster
end RectangularH3.ThirdG9
