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

theorem maskLocal (p : D.Transfer) (j : Fin (D.localK p.1+D.localQ p.1)) :
    D.transferMask p (D.groupMark (D.owner p.1) (D.groupPos p.1).1 j)=
      if D.transferKind p then decide (j.val<D.localK p.1)
        else decide (j=(D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2) := by
  unfold transferMask
  by_cases hk:D.transferKind p=true
  · rw [if_pos hk,if_pos hk,D.group_mark,D.localK_mark,D.localPos_mark_val]
    simp [group]
  · rw [if_neg hk,if_neg hk,D.source_groupMark]
    by_cases eq:j=(D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2
    · simp [eq]
    · have ne : D.groupMark (D.owner p.1) (D.groupPos p.1).1 j≠
        D.groupMark (D.owner p.1) (D.groupPos p.1).1
          ((D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2) :=
        fun h=>eq ((D.groupMark_inj _ _) h)
      simp [eq,ne]

/-- Different actual labels in one packet have different local rates,
with all group parameters unchanged. -/
theorem slopeDistinct (N P : ℕ) (hN : 0<N) (hP : 0<P)
    (x u : Fin r) (ne:x≠u) (same:D.group x=D.group u) :
    D.beta N P x≠D.beta N P u := by
  obtain ⟨j,hj⟩ := D.sameGroup_position u x same
  have hne : j.val≠(D.localPos u).val := by
    intro eq
    apply ne
    rw [←hj,←D.selfMark u]
    exact congrArg (D.groupMark (D.owner u) (D.groupPos u).1) (Fin.ext eq)
  rw [←hj,D.beta_mark]
  exact localBeta_inj2039 N P _ _ hN hP j.isLt (D.localPos u).isLt hne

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
  obtain ⟨j,hj,support⟩ := D.supportSameGroup p q hs same
  have hnj : j≠D.localPos p.1 := by
    intro eq
    apply ne
    rw [←hj,eq]
    exact D.selfMark p.1
  obtain ⟨ho,hr⟩ := D.local_coefficient2039 (D.owner p.1) (D.groupPos p.1).1 N P
    (hN p.1) (hP p.1) (D.localPos p.1) j p.2 hnj support x
  have hαs : D.alpha N (D.source p)=localAlpha2039 N (D.localQ p.1) (D.localK p.1)
      ((D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2).val := by
    rw [D.source_groupMark,D.alpha_mark]
  have hβs : D.beta N P (D.source p)=localBeta2039 N P (D.localQ p.1) (D.localK p.1)
      ((D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2).val := by
    rw [D.source_groupMark,D.beta_mark]
  have hαj : D.alpha N (D.l q)=localAlpha2039 N (D.localQ p.1) (D.localK p.1) j.val := by
    rw [←hj,D.alpha_mark]
  have hβj : D.beta N P (D.l q)=localBeta2039 N P (D.localQ p.1) (D.localK p.1) j.val := by
    rw [←hj,D.beta_mark]
  have hvelj : D.vel (D.l q) x=D.localVel (D.owner p.1) (D.groupPos p.1).1 j.val x := by
    rw [←hj,D.localVel_mark]
  have hvelu : D.vel p.1 x=D.localVel (D.owner p.1) (D.groupPos p.1).1 (D.localPos p.1).val x := by
    conv_lhs => rw [←D.selfMark p.1]
    rw [D.localVel_mark]
  unfold scaleA scaleB
  rw [hαs,hβs,hαj,hβj,hvelj,hvelu]
  constructor
  · exact ho
  · rw [hr,D.dest_local,←hj,D.maskLocal]
    unfold sign
    by_cases hi:x=D.localDest (D.owner p.1) (D.groupPos p.1).1 (D.localPos p.1) p.2
    · rw [if_pos hi,if_pos hi]
      by_cases hk:D.transferKind p=true
      · change (D.partitions (D.owner p.1)).kind (D.groupPos p.1).1 (D.localPos p.1) p.2=true at hk
        simp [transferKind,hk]
      · have hk' : (D.partitions (D.owner p.1)).kind (D.groupPos p.1).1 (D.localPos p.1) p.2≠true := hk
        simp [transferKind,hk']
    · simp [hi]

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
