import ThirdG9ActualBridgeFloorPlacement0245

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Expose the original donor support of the accepted mixed floor
placement by separating each ineligible mark into a temporary singleton
fibre. Only ordinal slots in unchanged eligible fibres survive. The
returned slot, full retained width, flags and degree are all original. -/
theorem g9_mixed_floor_paid_readback1521 {C : Type*} [Fintype C] {s : ℕ}
    (part : ℕ → C) (t L q v : ℕ) (eligible : Fin v ↪ C)
    (hEligible : ∀ i, t ≤ g8LiteralFibreLength0245 s part (eligible i))
    (ht : 6≤t) (hL : 4*t≤L) (hq : 1≤q) (hqt : q≤t-2)
    (hv : (L-t+1)/2≤v) (hOdd : q*(L-2*t+q+1)%2=1) :
    ∃ slot : G8OriginalStarPlacement0245 s part,
      let shape := g8_original_star_shape0245 part slot
      (∀ b, (¬∃ i,eligible i=b) → slot b=none) ∧
      (∀ b, g8ActualFibreSelections0134 (s:=s) part (g8_original_star_selector0245 part slot) b =
        (shape b).flags) ∧
      (∀ b, (shape b).legal (max 3 q+1)) ∧
      2*(∑ b,(shape b).degree)=q*(L-2*t+q+1)-1 := by
  classical
  let keep (b : C) := ∃ i, eligible i=b
  let tag (j : ℕ) : Fin (s+1) := ⟨j%(s+1),Nat.mod_lt _ (by omega)⟩
  let aux (j : ℕ) : C ⊕ Fin (s+1) :=
    if keep (part j) then .inl (part j) else .inr (tag j)
  let dest : Fin v ↪ C ⊕ Fin (s+1) :=
    ⟨fun j => .inl (eligible j),fun _ _ h => eligible.injective (Sum.inl.inj h)⟩
  have hMem (b : C) (hb : keep b) (i : Fin s) : aux i.val=Sum.inl b ↔ part i.val=b := by
    constructor
    · intro h
      change (if keep (part i.val) then Sum.inl (part i.val) else Sum.inr (tag i.val))=Sum.inl b at h
      split at h
      · exact Sum.inl.inj h
      · cases h
    · intro h
      change (if keep (part i.val) then Sum.inl (part i.val) else Sum.inr (tag i.val))=Sum.inl b
      rw [h,if_pos hb]
  have hLen (b : C) (hb : keep b) :
      g8LiteralFibreLength0245 s aux (Sum.inl b)=g8LiteralFibreLength0245 s part b := by
    unfold g8LiteralFibreLength0245
    exact @Fintype.card_congr _ _
      (@Subtype.fintype (Fin s) (fun i => aux i.val=Sum.inl b)
        (fun _ => Classical.propDecidable _) _)
      (@Subtype.fintype (Fin s) (fun i => part i.val=b)
        (fun _ => Classical.propDecidable _) _)
      { toFun := fun i => ⟨i.val,(hMem b hb _).mp i.property⟩
        invFun := fun i => ⟨i.val,(hMem b hb _).mpr i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hLeft (b : C) (hb : ¬keep b) : g8LiteralFibreLength0245 s aux (Sum.inl b)≤1 := by
    unfold g8LiteralFibreLength0245
    apply (@Fintype.card_le_one_iff _
      (@Subtype.fintype (Fin s) (fun i => aux i.val=Sum.inl b)
        (fun _ => Classical.propDecidable _) _)).mpr
    intro i j
    exfalso
    have hi := i.property
    change (if keep (part i.val.val) then Sum.inl (part i.val.val) else Sum.inr (tag i.val.val))=Sum.inl b at hi
    split at hi
    next hh => exact hb ((Sum.inl.inj hi) ▸ hh)
    next _ => cases hi
  have hRight (b : Fin (s+1)) : g8LiteralFibreLength0245 s aux (Sum.inr b)≤1 := by
    unfold g8LiteralFibreLength0245
    apply (@Fintype.card_le_one_iff _
      (@Subtype.fintype (Fin s) (fun i => aux i.val=Sum.inr b)
        (fun _ => Classical.propDecidable _) _)).mpr
    intro i j
    have h (x : {i : Fin s // aux i.val=Sum.inr b}) : x.val.val=b.val := by
      have hx := x.property
      change (if keep (part x.val.val) then Sum.inl (part x.val.val) else Sum.inr (tag x.val.val))=Sum.inr b at hx
      split at hx
      · cases hx
      · have he := congrArg Fin.val (Sum.inr.inj hx)
        change x.val.val%(s+1)=b.val at he
        rwa [Nat.mod_eq_of_lt (by have := x.val.isLt; omega)] at he
    exact Subtype.ext (Fin.ext ((h i).trans (h j).symm))
  obtain ⟨slot,_,hLegal,hMass⟩ :=
    g9_original_special_bridge_placement0245 (s:=s) aux t L q v dest
      (fun i => by
        change t≤g8LiteralFibreLength0245 s aux (Sum.inl (eligible i))
        rw [hLen _ ⟨i,rfl⟩]
        exact hEligible i) ht hL hq hqt hv hOdd
  have hNone (b : C ⊕ Fin (s+1)) (hSmall : g8LiteralFibreLength0245 s aux b≤1) :
      slot b=none := by
    cases hh : slot b with
    | none => rfl
    | some j =>
      have hl := hLegal b
      simp only [g8_original_star_shape0245,hh,G8SingleStarFibre0245.legal] at hl
      omega
  let original : G8OriginalStarPlacement0245 s part :=
    fun b => if hb : keep b then (slot (.inl b)).map (Fin.cast (hLen b hb)) else none
  have hShape (b : C) (hb : keep b) : g8_original_star_shape0245 part original b=
      g8_original_star_shape0245 aux slot (.inl b) := by
    cases he : slot (.inl b) with
    | none =>
      have ho : original b=none := by simp [original,hb,he]
      simp only [g8_original_star_shape0245,ho,he,hLen b hb]
    | some j =>
      have ho : original b=some (Fin.cast (hLen b hb) j) := by simp [original,hb,he]
      simp only [g8_original_star_shape0245,ho,he,Fin.val_cast,hLen b hb]
  have hSum :
      (∑ b : C ⊕ Fin (s+1),(g8_original_star_shape0245 aux slot b).degree)=
      ∑ b : C,(g8_original_star_shape0245 part original b).degree := by
    rw [Fintype.sum_sum_type]
    have hr : (∑ b : Fin (s+1),(g8_original_star_shape0245 aux slot (.inr b)).degree)=0 := by
      apply Finset.sum_eq_zero
      intro b _
      simp [g8_original_star_shape0245,hNone _ (hRight b),G8SingleStarFibre0245.degree]
    rw [hr,add_zero]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : keep b
    · rw [hShape b hb]
    · have ho : original b=none := dif_neg hb
      simp [g8_original_star_shape0245,ho,hNone _ (hLeft b hb),G8SingleStarFibre0245.degree]
  refine ⟨original,fun b hb => dif_neg hb,g8_original_star_shape_flags0245 part original,?_,?_⟩
  · intro b
    by_cases hb : keep b
    · rw [hShape b hb]
      exact hLegal _
    · have ho : original b=none := dif_neg hb
      simp [g8_original_star_shape0245,ho,G8SingleStarFibre0245.legal]
  rwa [hSum] at hMass

end
end RectangularH3.ThirdG9
