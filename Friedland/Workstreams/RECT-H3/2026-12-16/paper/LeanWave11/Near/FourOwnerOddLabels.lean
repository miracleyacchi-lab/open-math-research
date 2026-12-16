import FourOwnerOddOwners

namespace RectangularH3.FourOwner
noncomputable section
variable {a l m p : ℕ}

abbrev FirstLabels (m : ℕ) := Fin 1 ⊕ Fin m
abbrev SecondLabels (m l p : ℕ) := Fin l ⊕ (Fin p ⊕ Fin (m+1-l-p))

def firstSplit (m : ℕ) : FirstLabels m ≃ Fin (m+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def secondSplit (h : l+p≤m+1) : SecondLabels m l p ≃ Fin (m+1) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def firstColor (ha : 4*l≤a) (i : Fin l) : FirstLabels m → Option (Fin a) :=
  Sum.elim (fun _ => none) (fun _ => some (oddSlot ha (finRotate l i) 0))

def secondColor (ha : 4*l≤a) (i : Fin l) : SecondLabels m l p → Option (Fin a) :=
  Sum.elim (fun _ => some (oddSlot ha (finRotate l i) 0))
    (Sum.elim (fun _ => some (oddSlot ha i 1)) (fun _ => none))

theorem colors_legal (ha : 4*l≤a) (i : Fin l) :
    (∀ q : FirstLabels m, ∀ g ∈ firstColor ha i q,
      g≠oddSlot ha i 1 ∧ g≠finRotate a (oddSlot ha i 1)) ∧
    (∀ q : SecondLabels m l p, ∀ g ∈ secondColor ha i q,
      g≠oddSlot ha i 2 ∧ g≠finRotate a (oddSlot ha i 2)) := by
  have h := odd_edges_allowed ha i
  dsimp only at h
  refine ⟨?_,?_⟩
  · intro q g hg
    cases q with
    | inl q => simp [firstColor] at hg
    | inr q =>
      obtain rfl : g=oddSlot ha (finRotate l i) 0 := by simpa [firstColor,eq_comm] using hg
      exact h.1
  · intro q g hg
    rcases q with q|⟨q|q⟩
    · obtain rfl : g=oddSlot ha (finRotate l i) 0 := by simpa [secondColor,eq_comm] using hg
      exact h.2.1
    · obtain rfl : g=oddSlot ha i 1 := by simpa [secondColor,eq_comm] using hg
      exact h.2.2
    · simp [secondColor] at hg

theorem actual_odd_label_split {a m l : ℕ} (hl : 1≤l) (ha : 4*l≤a)
    (hab : a≤2*m+1) (hm : 4≤m) :
    let h := a-l
    let p := (m+1)-h
    let w := (m+1)-l-p
    Nonempty (FirstLabels m ≃ Fin (m+1)) ∧
    Nonempty (SecondLabels m l p ≃ Fin (m+1)) ∧
    2≤m ∧ 2≤w := by
  intro h p w
  have G := odd_first_plan (a:=a) (m:=m) (h:=(a:ℤ)-l) (l:=l)
    (by ring) (by omega) (by omega) (by omega) (by omega)
  have he : (p:ℤ) = max 0 ((m:ℤ)-((a:ℤ)-l)+1) := by dsimp [p,h]; omega
  have H := G.second_sender_two_waste
  rw [← he] at H
  have hh : l+p≤m+1 := by omega
  exact ⟨⟨firstSplit m⟩,⟨secondSplit hh⟩,by omega,by dsimp [w]; omega⟩

#print axioms colors_legal
#print axioms actual_odd_label_split
end
end RectangularH3.FourOwner
