import FAV24SymbolicLocalCoefficient2039
import FAV24GeneralPhysicalChart2039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- The original transfer coefficient mask, on the real global labels:
a singleton chosen source, or all true main points of the same packet. -/
def transferMask (p : D.Transfer) (x : Fin r) : Bool :=
  if D.transferKind p then decide (D.group x=D.group p.1 ∧ (D.localPos x).val<D.localK x)
  else decide (x=D.source p)

theorem maskEval_false (p : D.Transfer) : D.transferMask p p.1=false := by
  unfold transferMask
  by_cases hk:D.transferKind p=true
  · rw [if_pos hk]
    have he : D.localK p.1≤(D.localPos p.1).val := (of_decide_eq_true hk).1
    simp [not_lt.mpr he]
  · rw [if_neg hk]
    exact decide_eq_false (Ne.symm (D.sourceNotEval p))

theorem maskCross_false (p : D.Transfer) (x : Fin r) (h : D.group x≠D.group p.1) :
    D.transferMask p x=false := by
  unfold transferMask
  by_cases hk:D.transferKind p=true
  · simp [hk,h]
  · have ne : x≠D.source p := by
      intro eq
      apply h
      rw [eq,D.source_groupMark,D.group_mark]
      rfl
    simp [hk,ne]

theorem maskLocal (p : D.Transfer)
    (j : Fin ((D.partitions (D.owner p.1)).k (D.groupPos p.1).1+
      (D.partitions (D.owner p.1)).q (D.groupPos p.1).1)) :
    D.transferMask p (D.groupMark (D.owner p.1) (D.groupPos p.1).1 j)=
      if D.transferKind p then decide (j.val<D.localK p.1)
        else decide (j=(D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2) := by
  unfold transferMask
  by_cases hk:D.transferKind p=true
  · rw [if_pos hk,if_pos hk]
    let v := D.groupMark (D.owner p.1) (D.groupPos p.1).1 j
    have hg : D.group v=D.group p.1 :=
      D.group_mark (D.owner p.1) (D.groupPos p.1).1 j
    have hv : (D.localPos v).val=j.val :=
      D.localPos_mark_val (D.owner p.1) (D.groupPos p.1).1 j
    have hK : D.localK v=D.localK p.1 :=
      D.localK_mark (D.owner p.1) (D.groupPos p.1).1 j
    change decide (D.group v=D.group p.1 ∧ (D.localPos v).val<D.localK v)=
      decide (j.val<D.localK p.1)
    have read : (D.group v=D.group p.1 ∧ (D.localPos v).val<D.localK v) ↔ j.val<D.localK p.1 := by
      constructor
      · intro h
        calc
          j.val = (D.localPos v).val := hv.symm
          _ < D.localK v := h.2
          _ = D.localK p.1 := hK
      · intro h
        exact ⟨hg,by omega⟩
    by_cases h:j.val<D.localK p.1
    · exact (decide_eq_true (read.mpr h)).trans (decide_eq_true h).symm
    · exact (decide_eq_false (fun hv=>h (read.mp hv))).trans (decide_eq_false h).symm
  · rw [if_neg hk,if_neg hk]
    let z := (D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2
    have hs : D.source p=D.groupMark (D.owner p.1) (D.groupPos p.1).1 z := D.source_groupMark p
    have read : (D.groupMark (D.owner p.1) (D.groupPos p.1).1 j=D.source p)↔j=z := by
      exact ⟨fun h=>(D.groupMark_inj _ _) (h.trans hs),
        fun h=>(congrArg (D.groupMark (D.owner p.1) (D.groupPos p.1).1) h).trans hs.symm⟩
    by_cases h:j=z
    · exact (decide_eq_true (read.mpr h)).trans (decide_eq_true h).symm
    · exact (decide_eq_false (fun hv=>h (read.mp hv))).trans (decide_eq_false h).symm

/-- Different actual labels in one packet have different local rates,
with all group parameters unchanged. -/
theorem slopeDistinct (N P : ℕ) (hN : 0<N) (hP : 0<P)
    (x u : Fin r) (ne:x≠u) (same:D.group x=D.group u) :
    D.beta N P x≠D.beta N P u := by
  obtain ⟨j,hj⟩ := D.sameGroup_position u x same
  let i:=D.owner u
  let g:=(D.groupPos u).1
  let v:Fin ((D.partitions i).k g+(D.partitions i).q g):=j
  let w:Fin ((D.partitions i).k g+(D.partitions i).q g):=(D.groupPos u).2
  have hx : D.groupMark i g v=x := hj
  have hu : D.groupMark i g w=u := D.selfMark u
  have hne : v.val≠w.val := by
    intro eq
    exact ne (hx.symm.trans ((congrArg (D.groupMark i g) (Fin.ext eq)).trans hu))
  have hβx := (congrArg (D.beta N P) hx.symm).trans (D.beta_mark N P i g v)
  have hβu := (congrArg (D.beta N P) hu.symm).trans (D.beta_mark N P i g w)
  intro eq
  exact localBeta_inj2039 N P _ _ hN hP v.isLt w.isLt hne
    (hβx.symm.trans (eq.trans hβu))

/-- Actual local normalization, transported only within the same
physical packet. The exact order and coefficient are simultaneous. -/
theorem sameGroupNorm (N P : ℕ)
    (hN : ∀u:Fin r,D.localK u<N) (hP : ∀u:Fin r,D.localQ u<P)
    (p : D.Transfer) (q : D.Pair) (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p)
    (same : D.group (D.l q)=D.group p.1) (ne : D.l q≠p.1) (x : Fin a) :
    D.scaleA N p+min (D.beta N P (D.l q)) (D.beta N P p.1)≤
      D.scaleB N P p+min (D.alpha N (D.l q)) (D.alpha N p.1) ∧
    normLead2039 (D.alpha N (D.l q)) (D.alpha N p.1) (D.beta N P (D.l q)) (D.beta N P p.1)
      (D.scaleA N p) (D.scaleB N P p) (D.vel (D.l q) x) (D.vel p.1 x) =
      if x=D.dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := by
  obtain ⟨j0,hj0,support⟩ := D.supportSameGroup p q hs same
  let i:=D.owner p.1
  let g:=(D.groupPos p.1).1
  let k:=(D.partitions i).k g
  let t:=(D.partitions i).q g
  let u:Fin (k+t):=(D.groupPos p.1).2
  let j:Fin (k+t):=j0
  let z:Fin (k+t):=(D.partitions i).localPick g u p.2
  have hj : D.groupMark i g j=D.l q := hj0
  have hu : D.groupMark i g u=p.1 := D.selfMark p.1
  have hz : D.groupMark i g z=D.source p := (D.source_groupMark p).symm
  have hnj : j≠u := by
    intro eq
    exact ne (hj.symm.trans ((congrArg (D.groupMark i g) eq).trans hu))
  have hN' : k<N := hN p.1
  have hP' : t<P := hP p.1
  obtain ⟨ho,hr⟩ := D.local_coefficient2039 i g N P hN' hP' u j p.2 hnj support x
  have hαs := (congrArg (D.alpha N) hz.symm).trans (D.alpha_mark N i g z)
  have hβs := (congrArg (D.beta N P) hz.symm).trans (D.beta_mark N P i g z)
  have hαj := (congrArg (D.alpha N) hj.symm).trans (D.alpha_mark N i g j)
  have hβj := (congrArg (D.beta N P) hj.symm).trans (D.beta_mark N P i g j)
  have hαu := (congrArg (D.alpha N) hu.symm).trans (D.alpha_mark N i g u)
  have hβu := (congrArg (D.beta N P) hu.symm).trans (D.beta_mark N P i g u)
  have hvelj := (congrArg (fun v=>D.vel v x) hj.symm).trans (D.localVel_mark i g j x)
  have hvelu := (congrArg (fun v=>D.vel v x) hu.symm).trans (D.localVel_mark i g u x)
  have hmask := (congrArg (D.transferMask p) hj.symm).trans (D.maskLocal p j)
  unfold scaleA scaleB
  rw [hαs,hβs,hαj,hβj,hαu,hβu,hvelj,hvelu]
  constructor
  · exact ho
  · refine hr.trans ?_
    rw [hmask,D.dest_local]
    let dest := D.localDest i g u p.2
    change (if x=dest then
        if D.transferKind p then (if j.val<k then 1 else 0)
        else (if j=z then -1 else 0) else (0:ℂ)) =
      (if x=dest then
        (if (if D.transferKind p then decide (j.val<k) else decide (j=z)) then (D.sign p:ℂ) else 0)
        else 0)
    by_cases hi:x=dest
    · rw [if_pos hi,if_pos hi]
      unfold sign
      by_cases hk:D.transferKind p=true
      · rw [if_pos hk,if_pos hk,if_pos hk]
        by_cases h:j.val<k <;> simp [h]
      · rw [if_neg hk,if_neg hk,if_neg hk]
        by_cases h:j=z <;> simp [h]
    · rw [if_neg hi,if_neg hi]

/-- All ordinary owner/next directions and the eval diagonal are
explicitly zero. Across different true packet centers the mask is zero.
Thus actual physical leading coefficients are exactly the intended
singleton or main-combination vector, uniformly for every plan. -/
theorem physicalLead_eq (N P : ℕ)
    (hN : ∀u:Fin r,D.localK u<N) (hP : ∀u:Fin r,D.localQ u<P)
    (p : D.Transfer) (q : D.Pair) (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p)
    (x : Fin a) :
    packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
      (D.scaleA N) (D.scaleB N P) D.vel x q p =
      if x=D.dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := by
  classical
  have he := D.supportEval p q hs
  have ho : D.owner (D.l q)=D.owner p.1 := by rw [←he];exact q.2
  unfold packetLeadRow2039
  rw [he]
  by_cases h : D.l q=p.1
  · rw [if_pos (.inl h),h,D.maskEval_false]
    simp
  · by_cases hx:x=D.owner (D.l q) ∨ x=D.next (D.owner (D.l q))
    · rw [if_pos (.inr hx)]
      have hxd : x≠D.dest p := by
        rintro rfl
        rw [ho] at hx
        exact hx.elim (D.destAway p).1 (D.destAway p).2
      simp [hxd]
    · have h' : ¬(D.l q=p.1∨x=D.owner (D.l q)∨x=D.next (D.owner (D.l q))) :=
        fun hz=>hz.elim h hx
      rw [if_neg h']
      by_cases hg:D.group (D.l q)=D.group p.1
      · rw [if_pos hg]
        exact (D.sameGroupNorm N P hN hP p q hs hg h x).2
      · rw [if_neg hg,D.maskCross_false p _ hg]
        simp

end
end OwnerSystem2039
#print axioms OwnerSystem2039.sameGroupNorm
#print axioms OwnerSystem2039.physicalLead_eq
end RectangularH3.FA2039S
