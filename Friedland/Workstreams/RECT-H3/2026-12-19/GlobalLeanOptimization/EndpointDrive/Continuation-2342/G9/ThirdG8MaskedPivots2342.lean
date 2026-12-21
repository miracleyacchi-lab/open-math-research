import ThirdG8ActualNextPivotStratum2320
import ThirdG7BlockStratumReadback2258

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
theorem g8_actual_next_masked_pivots2342
    (C : G7RawPathChart K I J s) (row : P ↪ I) (col : P ↪ J)
    (hN : IsUnit (C.N.submatrix row col).det)
    (sel : Fin (s+1) → Prop) [DecidablePred sel] :
    ∃ (T : Type wP) (_ : Fintype T)
      (tags : T → G7StepBudgetCode P (EarlierChosen sel (Fin.last s)))
      (Leg : T → G7OriginalRawLeg C),
      (∀ t, (Leg t).m = g7_step_budget_slots C.m (tags t)
        (Fintype.card I - Fintype.card P) (Fintype.card J - Fintype.card P)) ∧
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
        ∃ t : T, G7OriginalStepStratum M row col X Y sel (tags t) ∧
          G8OldPivotGuard M row col X Y sel (tags t) ∧ G7OriginalLegRead C (Leg t) z hz (X (Fin.last s)) (Y (Fin.last s)) := by
  classical
  let C' : G7RawPathChart K I J s :=
    ⟨C.m,C.D,C.N,fun j => if sel j.castSucc then C.X j else 0,
      fun j => if sel j.castSucc then C.Y j else 0⟩
  obtain ⟨T,hT,tags,legs,hBudget,hLegs⟩ := g8_actual_next_pivot_stratum2320 C' row col hN sel
  let Leg (t : T) : G7OriginalRawLeg C :=
    ⟨(legs t).m,(legs t).D,(legs t).G,(legs t).X,(legs t).Y⟩
  refine ⟨T,hT,tags,Leg,hBudget,?_⟩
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
  obtain ⟨t,hTag,hGuard,ht⟩ := hLegs M Xm Ym z hz hM hXm hYm hr hdm hsm
  have hj : keep (Fin.last s) := Or.inr rfl
  have hXsel (i : EarlierChosen sel (Fin.last s)) : Xm i.val = X i.val :=
    if_pos (Or.inl i.property.2)
  have hYsel (i : EarlierChosen sel (Fin.last s)) : Ym i.val = Y i.val :=
    if_pos (Or.inl i.property.2)
  have hXlast : Xm (Fin.last s) = X (Fin.last s) := if_pos hj
  have hYlast : Ym (Fin.last s) = Y (Fin.last s) := if_pos hj
  refine ⟨t,?_,?_,?_⟩
  · exact (g7_original_step_stratum_same_selected M row col X Xm Y Ym sel (tags t)
      hXsel hYsel hXlast hYlast).mp hTag
  · have hL : g7PrefixL M col sel Xm (Fin.last s) = g7PrefixL M col sel X (Fin.last s) := by
      ext i j
      exact congrArg (fun x => donorFirstCoords M col x i) (hXsel j)
    have hR : g7PrefixR M row col sel Ym (Fin.last s) = g7PrefixR M row col sel Y (Fin.last s) := by
      ext i j
      exact congrArg (fun y => donorSecondCoords M row col y j) (hYsel i)
    dsimp only [G8OldPivotGuard] at hGuard ⊢
    rwa [hL,hR] at hGuard
  · change G7OriginalLegRead C' (legs t) z hz (X (Fin.last s)) (Y (Fin.last s))
    simpa only [Xm,Ym,if_pos hj] using ht

#print axioms g8_actual_next_masked_pivots2342
end RectangularH3.ThirdG9
