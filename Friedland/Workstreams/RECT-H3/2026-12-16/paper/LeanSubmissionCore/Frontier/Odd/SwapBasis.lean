import FourRoute

/-! Reserve both slots of a color-1 exclusive mark. Three alternatives
may then replace it in turn without changing any omitted graph slot. -/
namespace RectangularH3.Four.GroupSizes
noncomputable section

variable {x y b : ℕ} (D : GroupSizes x y b)

def switch (x y : ℕ) : Stamps x y := ⟨1,⟨0,by simp [marks]⟩⟩

def switchSlot (x y : ℕ) (i : Fin 2) : Slots x y := (switch x y,i)

private theorem dim2 (hx : 0 < x) : 0 < D.dim 2 := hx.trans_le (by simpa [marks] using D.hmin 2)
private theorem dim3 (hy : 0 < y) : 0 < D.dim 3 := hy.trans_le (by simpa [marks] using D.hmin 3)

def picksBoth (hx : 0 < x) (hy : 0 < y) (z : Fin 4) : D.Tests z ↪ Receives x y z :=
  let f := D.picks z
  if h : z = 2 then
    f.trans (Equiv.swap (f (some (h.symm ▸ (⟨0,D.dim2 hx⟩ : Fin (D.dim 2)))))
      ⟨switchSlot x y 0,h.symm⟩).toEmbedding
  else if h : z = 3 then
    f.trans (Equiv.swap (f (some (h.symm ▸ (⟨0,D.dim3 hy⟩ : Fin (D.dim 3)))))
      ⟨switchSlot x y 1,h.symm⟩).toEmbedding
  else f

def chosenBoth (hx : 0 < x) (hy : 0 < y) : D.Checked ↪ Slots x y where
  toFun a := (D.picksBoth hx hy a.1 a.2).val
  inj' := by
    intro ⟨k,i⟩ ⟨l,j⟩ he
    have hk : k = l := ((D.picksBoth hx hy k i).property.symm.trans
      (congrArg slotTarget he)).trans (D.picksBoth hx hy l j).property
    subst l
    exact congrArg (Sigma.mk k) ((D.picksBoth hx hy k).injective (Subtype.ext he))

theorem switch_chosen (hx : 0 < x) (hy : 0 < y) (i : Fin 2) :
    switchSlot x y i ∈ Set.range (D.chosenBoth hx hy) := by
  fin_cases i
  · refine ⟨⟨2,some ⟨0,D.dim2 hx⟩⟩,?_⟩
    change (D.picksBoth hx hy 2 (some _)).val = _
    simp [picksBoth,Function.Embedding.trans_apply]
  · refine ⟨⟨3,some ⟨0,D.dim3 hy⟩⟩,?_⟩
    change (D.picksBoth hx hy 3 (some _)).val = _
    simp [picksBoth,Function.Embedding.trans_apply, show (3:Fin 4) ≠ 2 by decide]

theorem anchor_chosenBoth (hx : 0 < x) (hy : 0 < y) (i : Fin 2) :
    anchorSlot x y i ∈ Set.range (D.chosenBoth hx hy) := by
  have h00 : (D.picks 2 none).val = anchorSlot x y 0 := by
    simp [picks,Function.Embedding.trans_apply]
  have h01 : (D.picks 3 none).val = anchorSlot x y 1 := by
    simp [picks,Function.Embedding.trans_apply,show (3:Fin 4) ≠ 2 by decide]
  have hne (i : Fin 2) : anchorSlot x y i ≠ switchSlot x y i := by
    intro h
    have he := congrArg (fun p : Slots x y => p.1.1) h
    exact (by decide : (0:Fin 4) ≠ 1) he
  fin_cases i
  · refine ⟨⟨2,none⟩,?_⟩
    change (D.picksBoth hx hy 2 none).val = _
    change ((Equiv.swap (D.picks 2 (some ⟨0,D.dim2 hx⟩))
      (⟨switchSlot x y 0,rfl⟩ : Receives x y 2)) (D.picks 2 none)).val = _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact h00
    · exact fun h => (by simp : (none : D.Tests 2) ≠ some ⟨0,D.dim2 hx⟩) ((D.picks 2).injective h)
    · exact fun h => hne 0 (h00.symm.trans (congrArg Subtype.val h))
  · refine ⟨⟨3,none⟩,?_⟩
    change (D.picksBoth hx hy 3 none).val = _
    change ((Equiv.swap (D.picks 3 (some ⟨0,D.dim3 hy⟩))
      (⟨switchSlot x y 1,rfl⟩ : Receives x y 3)) (D.picks 3 none)).val = _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact h01
    · exact fun h => (by simp : (none : D.Tests 3) ≠ some ⟨0,D.dim3 hy⟩) ((D.picks 3).injective h)
    · exact fun h => hne 1 (h01.symm.trans (congrArg Subtype.val h))

theorem picksBoth_mark_injective (hx : 0 < x) (hy : 0 < y) (z : Fin 4) :
    Function.Injective (fun j : D.Tests z => (D.picksBoth hx hy z j).val.1) := by
  intro i j h
  let p := D.picksBoth hx hy z i
  let q := D.picksBoth hx hy z j
  have hp : target p.val.1.1 p.val.2 = z := p.property
  have hq : target q.val.1.1 q.val.2 = z := q.property
  have ht : target p.val.1.1 p.val.2 = target p.val.1.1 q.val.2 := by
    have h' : p.val.1.1 = q.val.1.1 := congrArg Sigma.fst h
    rw [hp,h',hq]
  exact (D.picksBoth hx hy z).injective (Subtype.ext (Prod.ext h (target_inj _ ht)))

def alt (hd : 3 ≤ D.dim 1) (i : Fin 3) : D.Cols := ⟨1,Fin.castLE hd i⟩

theorem alt_inj (hd : 3 ≤ D.dim 1) : Function.Injective (D.alt hd) := by
  intro p q h
  exact (Fin.castLEEmb hd).injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem selected_switch (hd : 3 ≤ D.dim 1) :
    D.selected (switch x y) = D.alt hd 0 := rfl

def moved (hd : 3 ≤ D.dim 1) (i : Fin 3) : Stamps x y ↪ D.Cols :=
  D.selected.trans (Equiv.swap (D.alt hd 0) (D.alt hd i)).toEmbedding

theorem moved_color (hd : 3 ≤ D.dim 1) (i : Fin 3) (p : Stamps x y) :
    (D.moved hd i p).1 = p.1 := by
  change ((Equiv.swap (D.alt hd 0) (D.alt hd i)) (D.selected p)).1 = p.1
  by_cases h : D.selected p = D.alt hd 0
  · rw [h,Equiv.swap_apply_left]
    exact (congrArg Sigma.fst h).symm
  by_cases h' : D.selected p = D.alt hd i
  · rw [h',Equiv.swap_apply_right]
    exact (congrArg Sigma.fst h').symm
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  rfl

theorem moved_switch (hd : 3 ≤ D.dim 1) (i : Fin 3) :
    D.moved hd i (switch x y) = D.alt hd i := by
  change (Equiv.swap (D.alt hd 0) (D.alt hd i)) (D.selected (switch x y)) = _
  rw [D.selected_switch hd,Equiv.swap_apply_left]

theorem selected_eq_alt (hd : 3 ≤ D.dim 1) {p : Stamps x y} {j : Fin 3}
    (h : D.selected p = D.alt hd j) : p = switch x y := by
  have hColor : p.1 = (1 : Fin 4) := congrArg Sigma.fst h
  obtain ⟨c,k⟩ := p
  change c = 1 at hColor
  subst c
  have hk : k = (⟨0,by simp [marks]⟩ : Fin (marks x y 1)) := by
    apply Fin.ext
    have hh := k.isLt
    simp [marks] at hh
    exact hh
  subst k
  rfl

theorem moved_off_switch (hd : 3 ≤ D.dim 1) (i : Fin 3) {p : Stamps x y}
    (hp : p ≠ switch x y) : D.moved hd i p = D.selected p := by
  change (Equiv.swap (D.alt hd 0) (D.alt hd i)) (D.selected p) = D.selected p
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun h => hp (D.selected_eq_alt hd h)
  · exact fun h => hp (D.selected_eq_alt hd h)

end
end RectangularH3.Four.GroupSizes
