import SplitCoreIndex159

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153
noncomputable section

/-- Zero-based adjacent deletion: this is the first d choices in the
replay's sorted interval after the evaluation itself is removed. -/
theorem packetPick_exact_val {p d : ℕ} (hp : d≤p) (v : Fin (p+1)) (t : Fin d) :
    (packetPick97 hp v t).val = if t.val < v.val then t.val else t.val+1 := by
  change (v.succAbove ((Fin.castLEEmb hp) t)).val=_
  by_cases h : t.val<v.val
  · rw [if_pos h,Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [if_neg h,Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt h)]
    rfl

variable {a r : ℕ} {M : Fin a → ℕ}
variable (R : (Σ i,Fin (M i)) ≃ Fin r)
variable (w q : Fin a → ℕ) (paint : ∀ i,Fin (M i) → Fin a)

/-- The actual core covariance row goes to the lower physical label's
ink, matching the replay's mask read at min(mid,eval). -/
theorem literal_core_token_ink (i : Fin a) (v l : Fin (M i))
    (ho : StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val)) :
    (if (withSplitAddress R w q paint).order (R ⟨i,v⟩)<(R ⟨i,l⟩).val
      then (withSplitAddress R w q paint).ink (R ⟨i,v⟩) else axis (paint i l)) =
    axis (paint i (min v l)) := by
  rw [withSplitAddress_order,split_paint_at]
  by_cases h : v<l
  · rw [if_pos (ho h),min_eq_left h.le]
  · rw [if_neg (fun hh => h (ho.lt_iff_lt.mp hh)),min_eq_right (le_of_not_gt h)]

/-- Label-relative tail coordinate in the literal roster. -/
def tailTicketEvaluation {w q m : ℕ} (hw : w+q≤m) (h : Fin q) : Fin m :=
  segmentEmbedding hw h

/-- The selected tail coordinates are earlier tails in order, then
enough leading core coordinates to reach the donor deficiency. -/
def tailTicketPick {w q m d : ℕ} (hw : w+q≤m) (hd : d≤w)
    (h : Fin q) (_hh : h.val≤d) : Fin d ↪ Fin m where
  toFun t := ⟨if t.val<h.val then w+t.val else t.val-h.val,by
    have ht := t.isLt
    have hv := h.isLt
    split <;> omega⟩
  inj' := by
    intro t u he
    have hv := h.isLt
    have ht := t.isLt
    have hu := u.isLt
    have he := congrArg Fin.val he
    change (if t.val<h.val then w+t.val else t.val-h.val)=
      (if u.val<h.val then w+u.val else u.val-h.val) at he
    apply Fin.ext
    split at he <;> split at he <;> omega

@[simp] theorem tailTicketPick_val {w q m d : ℕ} (hw : w+q≤m) (hd : d≤w)
    (h : Fin q) (hh : h.val≤d) (t : Fin d) :
    (tailTicketPick hw hd h hh t).val = if t.val<h.val then w+t.val else t.val-h.val := rfl

/-- Actual row origin of a tail ticket's zero-based evaluation. -/
theorem literal_tail_ticket_eval (i : Fin a) (hw : w i+q i≤M i) (h : Fin (q i)) :
    (withSplitAddress R w q paint).tail (R ⟨i,tailTicketEvaluation hw h⟩)=some (h.val+1) := by
  rw [split_tail_at]
  change (if w i≤w i+h.val ∧ w i+h.val<w i+q i then
    some (w i+h.val-w i+1) else none)=some (h.val+1)
  rw [if_pos ⟨by omega,by have := h.isLt; omega⟩]
  congr 1
  omega

/-- Earlier-tail pure product paint and physical index. -/
theorem literal_tail_ticket_role (i : Fin a) (hw : w i+q i≤M i)
    (h : Fin (q i)) (u : Fin h.val) :
    let early : Fin (M i) := segmentEmbedding (show w i+h.val≤M i by have := h.isLt; omega) u
    (withSplitAddress R w q paint).atTail (R ⟨i,tailTicketEvaluation hw h⟩) (R ⟨i,early⟩)=
      .tail (u.val+1) (axis (paint i early)) := by
  let e : Fin (M i) := tailTicketEvaluation hw h
  let l : Fin (M i) := segmentEmbedding (show w i+h.val≤M i by have := h.isLt; omega) u
  change (withSplitAddress R w q paint).atTail (R ⟨i,e⟩) (R ⟨i,l⟩)=
    .tail (u.val+1) (axis (paint i l))
  have he : e.val=w i+h.val := rfl
  have hl : l.val=w i+u.val := rfl
  have hv := h.isLt
  have hu := u.isLt
  have hn : l≠e := fun hh => by have := congrArg Fin.val hh; omega
  have hr := split_earlier_tail_role_read R w q paint i e l hn
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have hx : l.val-w i+1=u.val+1 := by omega
  rwa [hx] at hr

theorem literal_tail_ticket_earlier (i : Fin a) (hw : w i+q i≤M i)
    (h : Fin (q i)) (l : Fin (M i)) (n : ℕ) (V : Coords a)
    (hr : (withSplitAddress R w q paint).atTail
      (R ⟨i,tailTicketEvaluation hw h⟩) (R ⟨i,l⟩)=.tail n V)
    (hn : n<h.val+1) :
    ∃ u : Fin h.val, l.val=w i+u.val := by
  obtain ⟨h0,_,he⟩ := literal_tail_index R w q paint i _ l n V hr
  refine ⟨⟨l.val-w i,by omega⟩,?_⟩
  change l.val=w i+(l.val-w i)
  omega

/-- The literal pure rows and the unnormalized nested tail rows use the
same enumerated earlier coordinates. This returns exactly the raw E
partition and earlier-coordinate covers used by the two row lemmas. -/
theorem literal_tail_ticket_selection (i : Fin a) {s d : ℕ} (hm : s+d=M i)
    (hw : w i+q i≤M i) (hd : d≤w i) (h : Fin (q i)) (hh : h.val≤d) :
    let e := tailTicketEvaluation hw h
    let early : Fin h.val ↪ Fin (M i) :=
      segmentEmbedding (show w i+h.val≤M i by have := h.isLt; omega)
    ∃ E : Fin s ⊕ Fin d ≃ Fin (M i),
      (∀ j, outPart E j=tailTicketPick hw hd h hh j) ∧
      (∀ u : Fin h.val, ∃ j, outPart E j=early u) ∧
      ∀ l n V, (withSplitAddress R w q paint).atTail (R ⟨i,e⟩) (R ⟨i,l⟩)=.tail n V →
        n<h.val+1 → ∃ u, early u=l := by
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 hm (tailTicketPick hw hd h hh)
  refine ⟨E,hE,?_,?_⟩
  · intro u
    let t : Fin d := ⟨u.val,lt_of_lt_of_le u.isLt hh⟩
    refine ⟨t,Fin.ext ?_⟩
    rw [hE,tailTicketPick_val,if_pos u.isLt]
    rfl
  · intro l n V hr hn
    obtain ⟨u,hu⟩ := literal_tail_ticket_earlier R w q paint i hw h l n V hr hn
    exact ⟨u,Fin.ext hu.symm⟩

/-- In an actual tail row the support kept by the middle combination is
exactly the entire leading core; its other packet, the evaluation, and
its tail neighbours are never mistaken for core coefficients. -/
theorem literal_tail_ticket_core_mask (i : Fin a) (hw : w i+q i≤M i)
    (h : Fin (q i)) (l : Fin (M i)) :
    (match (withSplitAddress R w q paint).atTail
        (R ⟨i,tailTicketEvaluation hw h⟩) (R ⟨i,l⟩) with
      | .core _ _ => true
      | _ => false) = decide (l.val<w i) := by
  let e : Fin (M i) := tailTicketEvaluation hw h
  let D := withSplitAddress R w q paint
  change (match D.atTail (R ⟨i,e⟩) (R ⟨i,l⟩) with
      | .core _ _ => true
      | _ => false) = decide (l.val<w i)
  have he : e.val=w i+h.val := rfl
  have hv := h.isLt
  have htail : w i≤e.val ∧ e.val<w i+q i := by omega
  by_cases hl : l.val<w i
  · rw [split_core_role_at_tail_read R w q paint i e l htail hl]
    simp [hl]
  · unfold D
    rw [SplitAddress.atTail]
    by_cases hb : R ⟨i,l⟩=R ⟨i,e⟩ ∨
        (withSplitAddress R w q paint).packet (R ⟨i,l⟩)≠
          (withSplitAddress R w q paint).packet (R ⟨i,e⟩)
    · rw [if_pos hb]
      simp [hl]
    · rw [if_neg hb,split_tail_at]
      have hs := not_ne_iff.mp (fun hh => hb (Or.inr hh))
      rw [split_packet_at,split_packet_at,if_pos htail.2] at hs
      have hx : l.val<w i+q i := by
        by_contra! hh
        rw [if_neg (show ¬l.val<w i+q i by omega)] at hs
        omega
      rw [if_pos ⟨by omega,hx⟩]
      simp [hl]

#print axioms packetPick_exact_val
#print axioms literal_core_token_ink
#print axioms literal_tail_ticket_selection
#print axioms literal_tail_ticket_core_mask
end
end RectangularH3.SmallWide.Split158

