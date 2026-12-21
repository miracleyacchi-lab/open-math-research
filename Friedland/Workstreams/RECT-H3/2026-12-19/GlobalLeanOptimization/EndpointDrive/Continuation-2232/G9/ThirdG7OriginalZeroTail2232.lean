import ThirdG7RawPrefixAppend2123
import ThirdG7OriginalSelectedAxes2123

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {s : ℕ}

noncomputable def G7RawPathChart.zeroTailX (C : G7RawPathChart K I J s) :
    Fin (s+1) → I → Localization.Away C.D := Fin.lastCases (0 : I → Localization.Away C.D) C.X
noncomputable def G7RawPathChart.zeroTailY (C : G7RawPathChart K I J s) :
    Fin (s+1) → J → Localization.Away C.D := Fin.lastCases (0 : J → Localization.Away C.D) C.Y

/-- Appending a zero label for the pivot-selection phase changes no
earlier diagonal or ordinary star equation. It does not add a donor
or put its numerical point into the finite choice of an old pivot.
The subsequent donor reconstruction still uses the actual new label. -/
theorem g7_original_zero_tail_selectors
    (C : G7RawPathChart K I J s) (z : Fin C.m → K) (hz : eval z C.D ≠ 0)
    (M : Matrix I J K) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
    (hX : ∀ j, g7PathEval C.D z hz ∘ C.X j = X j.castSucc)
    (hY : ∀ j, g7PathEval C.D z hz ∘ C.Y j = Y j.castSucc)
    (sel : Fin (s+1) → Prop)
    (hd : ∀ i, dotProduct (X i) (M *ᵥ Y i) = 0)
    (hs : ∀ i j, i < j → sel i →
      dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0) :
    let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
    let X₀ : Fin (s+1) → I → K := fun j => f ∘ C.zeroTailX j
    let Y₀ : Fin (s+1) → J → K := fun j => f ∘ C.zeroTailY j
    (∀ i : EarlierChosen sel (Fin.last s), X₀ i.val = X i.val ∧ Y₀ i.val = Y i.val) ∧
    (∀ i, dotProduct (X₀ i) (M *ᵥ Y₀ i) = 0) ∧
    (∀ i j, i < j → sel i →
      dotProduct (X₀ i) (M *ᵥ Y₀ j) = 0 ∧ dotProduct (X₀ j) (M *ᵥ Y₀ i) = 0) := by
  dsimp only
  let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
  let X₀ : Fin (s+1) → I → K := fun j => f ∘ C.zeroTailX j
  let Y₀ : Fin (s+1) → J → K := fun j => f ∘ C.zeroTailY j
  have hXc (i : Fin s) : X₀ i.castSucc = X i.castSucc := by
    change f ∘ Fin.lastCases (0 : I → Localization.Away C.D) C.X i.castSucc = _
    rw [Fin.lastCases_castSucc]
    exact hX i
  have hYc (i : Fin s) : Y₀ i.castSucc = Y i.castSucc := by
    change f ∘ Fin.lastCases (0 : J → Localization.Away C.D) C.Y i.castSucc = _
    rw [Fin.lastCases_castSucc]
    exact hY i
  have hXz : X₀ (Fin.last s) = 0 := by
    change f ∘ Fin.lastCases (0 : I → Localization.Away C.D) C.X (Fin.last s) = 0
    rw [Fin.lastCases_last]
    exact funext fun _ => map_zero f
  have hYz : Y₀ (Fin.last s) = 0 := by
    change f ∘ Fin.lastCases (0 : J → Localization.Away C.D) C.Y (Fin.last s) = 0
    rw [Fin.lastCases_last]
    exact funext fun _ => map_zero f
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i.val with ⟨j,hj⟩ | hlast
    · rw [hj]
      exact ⟨hXc j,hYc j⟩
    · exact ((lt_irrefl (Fin.last s)) (by simpa only [hlast] using i.property.1)).elim
  · intro i
    change dotProduct (X₀ i) (M *ᵥ Y₀ i) = 0
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · rw [hXc,hYc]
      exact hd _
    · rw [hXz,zero_dotProduct]
  · intro i j hij hs'
    change dotProduct (X₀ i) (M *ᵥ Y₀ j) = 0 ∧ dotProduct (X₀ j) (M *ᵥ Y₀ i) = 0
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl
      · rw [hXc i,hXc j,hYc i,hYc j]
        exact hs _ _ hij hs'
      · exact ((not_lt_of_ge (Fin.le_last _)) hij).elim
    · simp [hYz,hXz]

#print axioms g7_original_zero_tail_selectors
end RectangularH3.ThirdG9
