import X2PrimaryIncidence0857

namespace RectangularH3.X2
open Module LinearMap Submodule
open scoped BigOperators

variable {K : Type*} [Field K] {b m : ℕ}

private def skipBand1352 (s w : ℕ) (hM : m + w ≤ b) :
    Fin m ↪ Fin b where
  toFun j := ⟨if j.val < s then j.val else j.val + w, by
    have hj := j.isLt
    split <;> omega⟩
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have h' := congrArg Fin.val h
    change (if i.val < s then i.val else i.val + w) =
      (if j.val < s then j.val else j.val + w) at h'
    apply Fin.ext
    split at h' <;> split at h' <;> omega

private theorem skipBand_avoid1352 (s w : ℕ) (hM : m + w ≤ b)
    (i : Fin b) (hs : s ≤ i.val) (hw : i.val < s+w) (j : Fin m) :
    skipBand1352 s w hM j ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  change (if j.val < s then j.val else j.val+w) = i.val at h'
  split at h' <;> omega

noncomputable def cotypeCoordinateFrame1352 (e : Fin m ↪ Fin b) :
    (Fin m → K) →ₗ[K] (Fin b → K) :=
  Fintype.linearCombination K (fun j => (Pi.single (e j) 1 : Fin b → K))

theorem cotype_coordinate_injective1352 (e : Fin m ↪ Fin b) :
    Function.Injective (cotypeCoordinateFrame1352 (K:=K) e) := by
  have h := (Pi.basisFun K (Fin b)).linearIndependent.comp e e.injective
  have he : ((Pi.basisFun K (Fin b)) ∘ e) =
      (fun j => (Pi.single (e j) 1 : Fin b → K)) := by
    funext j
    exact Pi.basisFun_apply K (Fin b) (e j)
  rw [he] at h
  exact linearIndependent_iff_injective_fintypeLinearCombination.mp h

private theorem coordinate_frame_avoids1352 (e : Fin m ↪ Fin b) (i : Fin b)
    (hi : ∀ j, e j ≠ i) (v : Fin m → K) :
    cotypeCoordinateFrame1352 e v i = 0 := by
  simp only [cotypeCoordinateFrame1352,Fintype.linearCombination_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [Pi.single_eq_of_ne (hi j).symm,mul_zero]

/-- Concrete coordinate test for the triple-intersection guard.
The three holes partition the ambient coordinates, but may have
fewer coordinates than the maximum available codimension. -/
theorem cotype_three_coordinate_witness1352 {m₁ m₂ m₃ : ℕ}
    (h₁ : m₁ ≤ b) (h₂ : m₂ ≤ b) (h₃ : m₃ ≤ b)
    (h : m₁+m₂+m₃ ≤ 2*b) :
    ∃ (e₁ : Fin m₁ ↪ Fin b) (e₂ : Fin m₂ ↪ Fin b) (e₃ : Fin m₃ ↪ Fin b),
      Disjoint (LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e₁) ⊓
        LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e₂))
        (LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e₁) ⊓
          LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e₃)) := by
  let w₁ := b-m₁
  let w₂ := min (b-m₂) (b-w₁)
  let w₃ := b-w₁-w₂
  have hw₁ : m₁+w₁ ≤ b := by dsimp [w₁]; omega
  have hw₂ : m₂+w₂ ≤ b := by
    have hm := min_le_left (b-m₂) (b-w₁)
    dsimp [w₂] at *
    omega
  have h12 : w₁+w₂ ≤ b := by
    have hm := min_le_right (b-m₂) (b-w₁)
    dsimp [w₂,w₁] at *
    omega
  have hw₃ : m₃+w₃ ≤ b := by
    dsimp [w₃,w₂,w₁]
    omega
  -- At most b-wj columns are needed. Start with the full complement
  -- of the jth hole, then use its first mj columns.
  let f₁ : Fin (b-w₁) ↪ Fin b := skipBand1352 0 w₁ (by omega)
  let f₂ : Fin (b-w₂) ↪ Fin b := skipBand1352 w₁ w₂ (by omega)
  let f₃ : Fin (b-w₃) ↪ Fin b := skipBand1352 (w₁+w₂) w₃ (by omega)
  let e₁ : Fin m₁ ↪ Fin b := (Fin.castLEEmb (by omega : m₁ ≤ b-w₁)).trans f₁
  let e₂ : Fin m₂ ↪ Fin b := (Fin.castLEEmb (by omega : m₂ ≤ b-w₂)).trans f₂
  let e₃ : Fin m₃ ↪ Fin b := (Fin.castLEEmb (by omega : m₃ ≤ b-w₃)).trans f₃
  refine ⟨e₁,e₂,e₃,Submodule.disjoint_def.mpr ?_⟩
  intro v h12v h13v
  obtain ⟨x,hx⟩ := h12v.1
  obtain ⟨y,hy⟩ := h12v.2
  obtain ⟨z,hz⟩ := h13v.2
  funext i
  by_cases hA : i.val < w₁
  · rw [← hx]
    exact coordinate_frame_avoids1352 e₁ i
      (fun j => skipBand_avoid1352 (m:=b-w₁) 0 w₁ (by omega) i (by omega) (by omega)
        ((Fin.castLEEmb (by omega : m₁ ≤ b-w₁)) j)) x
  by_cases hB : i.val < w₁+w₂
  · rw [← hy]
    exact coordinate_frame_avoids1352 e₂ i
      (fun j => skipBand_avoid1352 (m:=b-w₂) w₁ w₂ (by omega) i (by omega) hB
        ((Fin.castLEEmb (by omega : m₂ ≤ b-w₂)) j)) y
  · rw [← hz]
    exact coordinate_frame_avoids1352 e₃ i
      (fun j => skipBand_avoid1352 (m:=b-w₃) (w₁+w₂) w₃ (by omega) i (by omega)
        (by have hi := i.isLt; dsimp [w₃]; omega)
        ((Fin.castLEEmb (by omega : m₃ ≤ b-w₃)) j)) z

#print axioms cotype_coordinate_injective1352
#print axioms cotype_three_coordinate_witness1352
end RectangularH3.X2
