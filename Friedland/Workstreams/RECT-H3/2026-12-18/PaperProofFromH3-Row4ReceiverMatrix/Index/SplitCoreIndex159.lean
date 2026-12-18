import SplitIndex158

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153
noncomputable section

variable {a r : ℕ} {M : Fin a → ℕ}
variable (R : (Σ i,Fin (M i)) ≃ Fin r)
variable (w q : Fin a → ℕ) (paint : ∀ i,Fin (M i) → Fin a)

/-- Core roles at a nontail evaluation are precisely the other labels in
the evaluation's own leading core or trailing plain block. This is the
inverse at the actual roster, not a second independently generated role. -/
theorem literal_core_index (i : Fin a) (v l : Fin (M i)) (n : ℕ) (V : Coords a)
    (hv : v.val<w i ∨ w i+q i≤v.val)
    (hr : (withSplitAddress R w q paint).atCore (R ⟨i,v⟩) (R ⟨i,l⟩)=.core n V) :
    l≠v ∧ n=(R ⟨i,l⟩).val ∧ V=axis (paint i l) ∧
      ((v.val<w i ∧ l.val<w i) ∨
        (w i+q i≤v.val ∧ w i+q i≤l.val)) := by
  let D := withSplitAddress R w q paint
  change D.atCore (R ⟨i,v⟩) (R ⟨i,l⟩)=.core n V at hr
  by_cases hb : R ⟨i,l⟩=R ⟨i,v⟩ ∨ D.packet (R ⟨i,l⟩)≠D.packet (R ⟨i,v⟩)
  · rw [SplitAddress.atCore,if_pos hb] at hr
    contradiction
  have hne : l≠v := fun h => hb (Or.inl (congrArg (fun u => R ⟨i,u⟩) h))
  have hs : D.packet (R ⟨i,l⟩)=D.packet (R ⟨i,v⟩) :=
    not_ne_iff.mp (fun hh => hb (Or.inr hh))
  unfold D at hs
  rw [split_packet_at,split_packet_at] at hs
  unfold D at hr
  rw [SplitAddress.atCore,if_neg hb,split_tail_at] at hr
  by_cases ht : w i≤l.val ∧ l.val<w i+q i
  · rw [if_pos ht] at hr
    contradiction
  · rw [if_neg ht,withSplitAddress_order,split_paint_at] at hr
    have he := CoreRole.core.inj hr
    refine ⟨hne,he.1.symm,he.2.symm,?_⟩
    rcases hv with hv|hv
    · left
      refine ⟨hv,?_⟩
      rw [if_pos (show v.val<w i+q i by omega)] at hs
      by_contra! hl
      rw [if_neg (show ¬l.val<w i+q i by omega)] at hs
      omega
    · right
      refine ⟨hv,?_⟩
      rw [if_neg (show ¬v.val<w i+q i by omega)] at hs
      by_contra! hl
      rw [if_pos hl] at hs
      omega

/-- Forward exact interpretation for either core block. -/
theorem literal_core_role (i : Fin a) (v l : Fin (M i))
    (hne : l≠v) (hsame : (v.val<w i ∧ l.val<w i) ∨
      (w i+q i≤v.val ∧ w i+q i≤l.val)) :
    (withSplitAddress R w q paint).atCore (R ⟨i,v⟩) (R ⟨i,l⟩)=
      .core (R ⟨i,l⟩).val (axis (paint i l)) := by
  rcases hsame with hl|hl
  · exact split_core_role_read R w q paint i v l hne hl.1 hl.2
  · have hn : R ⟨i,l⟩≠R ⟨i,v⟩ := by
      intro he
      have hh := congrArg (fun (u : Σ i,Fin (M i)) => u.2.val) (R.injective he)
      exact hne (Fin.ext hh)
    have hv : ¬v.val<w i+q i := by omega
    have hx : ¬l.val<w i+q i := by omega
    simp [SplitAddress.atCore,hn,hv,hx]

/-- Translate a packet-relative coordinate to a raw owner coordinate. -/
def segmentEmbedding {base len m : ℕ} (h : base+len≤m) : Fin len ↪ Fin m where
  toFun j := ⟨base+j.val,by have := j.isLt; omega⟩
  inj' := by
    intro j l hh
    have he := congrArg Fin.val hh
    apply Fin.ext
    change base+j.val=base+l.val at he
    omega

@[simp] theorem segmentEmbedding_val {base len m : ℕ} (h : base+len≤m) (j : Fin len) :
    (segmentEmbedding h j).val=base+j.val := rfl

theorem segmentEmbedding_range {base len m : ℕ} (h : base+len≤m) (l : Fin m) :
    (∃ u : Fin len, segmentEmbedding h u=l) ↔ base≤l.val ∧ l.val<base+len := by
  constructor
  · rintro ⟨u,rfl⟩
    simp only [segmentEmbedding_val]
    have := u.isLt
    omega
  · intro hl
    refine ⟨⟨l.val-base,by omega⟩,Fin.ext ?_⟩
    change base+(l.val-base)=l.val
    omega

theorem literal_core_evaluation (i : Fin a) (v : Fin (M i))
    (hv : v.val<w i ∨ w i+q i≤v.val) :
    (withSplitAddress R w q paint).tail (R ⟨i,v⟩)=none := by
  rw [split_tail_at,if_neg]
  omega

/-- Select the earliest d raw coordinates other than this evaluation,
in exactly its own continuous core/zero-tail packet. The role-cover
conclusion can be fed unchanged to literal_selected_core. -/
theorem literal_core_selection (i : Fin a) {s d p base : ℕ}
    (hm : s+d=M i) (hp : d≤p) (hend : base+(p+1)≤M i)
    (hband : (base=0 ∧ p+1=w i) ∨
      (base=w i+q i ∧ base+(p+1)=M i))
    (horder : StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val))
    (v : Fin (p+1)) :
    let C := segmentEmbedding hend
    ∃ E : Fin s ⊕ Fin d ≃ Fin (M i),
      (∀ j, outPart E j=C (packetPick97 hp v j)) ∧
      (withSplitAddress R w q paint).tail (R ⟨i,C v⟩)=none ∧
      (∀ j, (withSplitAddress R w q paint).atCore (R ⟨i,C v⟩) (R ⟨i,outPart E j⟩)=
        .core (R ⟨i,outPart E j⟩).val (axis (paint i (outPart E j)))) ∧
      ∀ j l n U,
        (withSplitAddress R w q paint).atCore (R ⟨i,C v⟩) (R ⟨i,l⟩)=.core n U →
        n≤(R ⟨i,outPart E j⟩).val → ∃ t, outPart E t=l := by
  let C := segmentEmbedding hend
  change ∃ E : Fin s ⊕ Fin d ≃ Fin (M i), _
  have hc (u : Fin (p+1)) : base≤(C u).val ∧ (C u).val<base+(p+1) :=
    (segmentEmbedding_range hend _).mp ⟨u,rfl⟩
  have hnotail : (C v).val<w i ∨ w i+q i≤(C v).val := by
    have hh := hc v
    rcases hband with hh'|hh' <;> omega
  have hordc : StrictMono (fun u : Fin (p+1) => (R ⟨i,C u⟩).val) := by
    intro x y hxy
    apply horder
    change base+x.val<base+y.val
    exact Nat.add_lt_add_left hxy _
  obtain ⟨E,hE,hcov⟩ := earlier_core_pivot_covers hm hp C
    (fun l => (R ⟨i,l⟩).val) hordc v
  refine ⟨E,hE,literal_core_evaluation R w q paint i _ hnotail,?_,?_⟩
  · intro j
    rw [hE]
    refine literal_core_role R w q paint i (C v) (C (packetPick97 hp v j)) ?_ ?_
    · exact C.injective.ne (Fin.succAbove_ne v _)
    · have hx := hc v
      have hy := hc (packetPick97 hp v j)
      rcases hband with hh|hh <;> omega
  · intro j l n U hrole hn
    obtain ⟨hnv,rfl,_,hsame⟩ := literal_core_index R w q paint i (C v) l n U hnotail hrole
    have hl : base≤l.val ∧ l.val<base+(p+1) := by
      have hl' := l.isLt
      have hx := hc v
      rcases hband with hh|hh <;> rcases hsame with hs|hs <;> omega
    obtain ⟨u,rfl⟩ := (segmentEmbedding_range hend l).mpr hl
    exact hcov j u (fun he => hnv (congrArg C he)) hn

#print axioms literal_core_index
#print axioms literal_core_selection
end
end RectangularH3.SmallWide.Split158

