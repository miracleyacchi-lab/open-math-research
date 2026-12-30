import FAV24SlotRecipes2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S

/-- Actual smallest d main indices excluding the evaluation position,
in the paper's zero-based encoding. -/
def mainPick2039 {k q d : ℕ} (fit : d+1≤k) (u : Fin k) (w : Fin d) : Fin (k+q) :=
  ⟨if w.val<u.val then w.val else w.val+1,by split <;> omega⟩

theorem mainPick_injective2039 {k q d : ℕ} (fit : d+1≤k) (u : Fin k) :
    Function.Injective (mainPick2039 (q:=q) fit u) := by
  intro x y h
  apply Fin.ext
  have h := congrArg Fin.val h
  unfold mainPick2039 at h
  simp only at h
  split at h <;> split at h <;> omega

theorem mainPick_not_eval2039 {k q d : ℕ} (fit : d+1≤k) (u : Fin k) (w : Fin d) :
    mainPick2039 (q:=q) fit u w≠Fin.castLEEmb (show k≤k+q by omega) u := by
  intro h
  have h := congrArg Fin.val h
  change (if w.val<u.val then w.val else w.val+1)=u.val at h
  split at h <;> omega

lemma mainPick_main2039 {k q d : ℕ} (fit : d+1≤k) (u : Fin k) (w : Fin d) :
    (mainPick2039 (q:=q) fit u w).val<k := by
  unfold mainPick2039
  simp only
  split <;> omega

lemma mainPick_min2039 {k q d : ℕ} (fit : d+1≤k) (u : Fin k) (w : Fin d) :
    min (mainPick2039 (q:=q) fit u w).val u.val<d := by
  unfold mainPick2039
  simp only
  split
  · rw [min_eq_left (by omega)]
    omega
  · rw [min_eq_right (by omega)]
    omega

/-- Earlier terminal indices, then precisely d-h remaining main
indices at a terminal evaluation h, where h is zero-based. -/
def tailPick2039 {k q d : ℕ} (fit : d+1≤k) (_tailFit : q≤d) (h : Fin q) (w : Fin d) :
    Fin (k+q) :=
  ⟨if w.val<h.val then k+w.val else w.val-h.val,by split <;> omega⟩

theorem tailPick_injective2039 {k q d : ℕ} (fit : d+1≤k) (tailFit : q≤d) (h : Fin q) :
    Function.Injective (tailPick2039 fit tailFit h) := by
  intro x y eq
  apply Fin.ext
  have eq := congrArg Fin.val eq
  unfold tailPick2039 at eq
  simp only at eq
  split at eq <;> split at eq <;> omega

theorem tailPick_not_eval2039 {k q d : ℕ} (fit : d+1≤k) (tailFit : q≤d)
    (h : Fin q) (w : Fin d) :
    tailPick2039 fit tailFit h w≠(⟨k+h.val,by omega⟩:Fin (k+q)) := by
  intro eq
  have eq := congrArg Fin.val eq
  unfold tailPick2039 at eq
  simp only at eq
  split at eq <;> omega

lemma tailPick_earlier2039 {k q d : ℕ} (fit : d+1≤k) (tailFit : q≤d)
    (h : Fin q) (w : Fin d) (hw : w.val<h.val) :
    (tailPick2039 fit tailFit h w).val=k+w.val := by
  simp [tailPick2039,hw]

lemma tailPick_main2039 {k q d : ℕ} (fit : d+1≤k) (tailFit : q≤d)
    (h : Fin q) (w : Fin d) (hw : h.val≤w.val) :
    (tailPick2039 fit tailFit h w).val=w.val-h.val := by
  simp [tailPick2039,show ¬w.val<h.val by omega]

/-- A d-coordinate selection can be completed to the actual m-owner
coordinate partition used by Packet.kernel_assignment. -/
theorem extend_selection2039 {m k d : ℕ} (count : k+d=m) (sel : Fin d↪Fin m) :
    ∃ e:Fin k⊕Fin d≃Fin m,∀ j,e (.inr j)=sel j := by
  classical
  let C := {t:Fin m//t∉Set.range sel}
  have hc : Fintype.card C=k := by
    have h := Fintype.card_subtype_compl (fun t:Fin m=>t∈Set.range sel)
    have hr : Fintype.card {x:Fin m // x∈Set.range sel}=d := by
      let e : Fin d≃{x:Fin m // x∈Set.range sel} := Equiv.ofInjective sel sel.injective
      have h := Fintype.card_congr e
      rw [Fintype.card_fin] at h
      exact h.symm
    rw [hr,Fintype.card_fin] at h
    change Fintype.card C=m-d at h
    omega
  let f : Fin k≃C := (Fintype.equivFinOfCardEq hc).symm
  let u : Fin k⊕Fin d→Fin m := Sum.elim (fun i=>(f i).1) sel
  have inj : Function.Injective u := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (f.injective (Subtype.ext h))
    · exact False.elim ((f x).2 ⟨y,h.symm⟩)
    · exact False.elim ((f y).2 ⟨x,h⟩)
    · exact congrArg Sum.inr (sel.injective h)
  have sur : Function.Surjective u := by
    intro t
    by_cases h:t∈Set.range sel
    · obtain ⟨j,rfl⟩ := h
      exact ⟨.inr j,rfl⟩
    · exact ⟨.inl (f.symm ⟨t,h⟩),congrArg Subtype.val (f.apply_symm_apply _)⟩
  exact ⟨Equiv.ofBijective u ⟨inj,sur⟩,fun j=>rfl⟩

#print axioms mainPick_injective2039
#print axioms mainPick_not_eval2039
#print axioms mainPick_min2039
#print axioms tailPick_injective2039
#print axioms tailPick_not_eval2039
#print axioms tailPick_main2039
#print axioms extend_selection2039
end RectangularH3.FA2039S
