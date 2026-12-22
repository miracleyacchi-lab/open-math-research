import HallMask0411

namespace RectangularH3.Backwards107
open scoped BigOperators

def rotateWidth0411 (d : Fin 7→ℕ) (k : Fin 7) : Fin 7→ℕ := fun i => d (i+k)

private theorem next_rotate (i k : Fin 7) :
    finRotate 7 (i+k)=finRotate 7 i+k := by
  revert i k
  decide +kernel

private theorem prev_rotate (i k : Fin 7) :
    (finRotate 7).symm (i+k)=(finRotate 7).symm i+k := by
  revert i k
  decide +kernel

private theorem owner_rotate (d : Fin 7→ℕ) (k i : Fin 7) :
    widthOwner0411 (rotateWidth0411 d k) i=widthOwner0411 d (i+k) := by
  unfold widthOwner0411 rotateWidth0411
  congr 2 <;> simp only [add_assoc,add_comm]

private theorem edge_rotate (d : Fin 7→ℕ) (k i g : Fin 7)
    (h : widthEdge0411 d (i+k) (g+k)=true) :
    widthEdge0411 (rotateWidth0411 d k) i g=true := by
  unfold widthEdge0411 at h ⊢
  apply decide_eq_true
  have h' := of_decide_eq_true h
  simp only [owner_rotate,prev_rotate] at h' ⊢
  obtain ⟨hl,hl',hs,hd⟩ := h'
  refine ⟨?_,?_,hs,hd⟩
  · intro he
    exact hl (by rw [he])
  · intro he
    exact hl' (by rw [next_rotate,he])

/-- Rotation preserves all literal owner labels and matching; it is used
only to select a maximal first width for the arithmetic contradiction. -/
theorem width_match_rotate0411 {d : Fin 7→ℕ} (ρ : Fin 7≃Fin 7)
    (h : ∀ g,widthEdge0411 d (ρ.symm g) g=true) (k : Fin 7) :
    ∃ ρ' : Fin 7≃Fin 7, ∀ g,widthEdge0411 (rotateWidth0411 d k) (ρ'.symm g) g=true := by
  let e : Fin 7≃Fin 7 := Equiv.addRight k
  let ρ' := (e.trans ρ).trans e.symm
  refine ⟨ρ',?_⟩
  intro g
  apply edge_rotate d k
  have hEq : ρ'.symm g+k=ρ.symm (g+k) := by
    change e (e.symm (ρ.symm (e g)))=ρ.symm (e g)
    rw [Equiv.apply_symm_apply]
  rw [hEq]
  exact h (g+k)

theorem width_match_max_front0411 {d : Fin 7→ℕ}
    (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13)
    (ρ : Fin 7≃Fin 7) (hρ : ∀ g,widthEdge0411 d (ρ.symm g) g=true) :
    ∃ d' : Fin 7→ℕ, ∃ ρ' : Fin 7≃Fin 7,
      (∀ i,d' i≤d' 0) ∧ 2≤d' 0 ∧ d' 0≤4 ∧ (∑ i,d' i)=13 ∧
      ∀ g,widthEdge0411 d' (ρ'.symm g) g=true := by
  classical
  obtain ⟨k,hk,hMax⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  let d' := rotateWidth0411 d k
  have hfirst : d' 0=d k := by simp [d',rotateWidth0411]
  have hdom (i : Fin 7) : d' i≤d' 0 := by
    rw [hfirst]
    exact hMax _ (Finset.mem_univ _)
  have hsum : (∑ i,d' i)=13 := by
    unfold d' rotateWidth0411
    rw [←hs]
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _=>rfl)
  have hlow : 2≤d' 0 := by
    by_contra! hn
    have hf : ∀ i : Fin 7,d' i≤1 := fun i=>by have:=hdom i;omega
    have hle : (∑ i,d' i)≤∑ i : Fin 7,(1:ℕ) := Finset.sum_le_sum (fun i _=>hf i)
    simp [hsum] at hle
  obtain ⟨ρ',hρ'⟩ := width_match_rotate0411 ρ hρ k
  exact ⟨d',ρ',hdom,hlow,(by rw [hfirst]; exact hD k),hsum,hρ'⟩

#print axioms width_match_max_front0411
end RectangularH3.Backwards107
