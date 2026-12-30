import QRDistinctPlanSoundV2_2039

/- A compact witness to every availability disjunction in a real
   distinct-source group plan. The old direct predicate searches many
   possible private cells for each receiver coordinate. This evidence
   checks each genuine assigned/private row only once, and then checks
   the receiver strip by simple membership. It has no numerical rank
   data and its soundness implies the original exact structural gate. -/
namespace RectangularH3.FAOriginalQR2039
open RectangularH3.FBOriginalV24
noncomputable section
variable (p:QRPairSpec2039) (plan:QRGroupPlanData2039 p)
local notation "A" => QRLA2039 p
local notation "Bt" => QRLBdst2039 p
local notation "U" => QRLU2039 p
local notation "P" => QRLPrivate2039 p
local notation "G" => Fin plan.ng
local notation "Q" => {h:P // (qrlt p).marked=1 ∧ (qrlocalPrivateOwner p h).val=qrlCp p}

structure QRGroupPlanEvidence2039 where
  assigned : G→A→Option U
  privateRow : G→A→Option P
  lastRow : G→A→Bool
  targetPrivate : G→Option P

variable (ev:QRGroupPlanEvidence2039 p plan)

def qrGroupAssignedAt2039 (g:G) (a:A) : Prop :=
  match ev.assigned g a with
    | none => True
    | some u => plan.assign u=some g ∧ qrlocalFreeA p u=a

def qrGroupPrivateAt2039 (g:G) (a:A) : Prop :=
  match ev.privateRow g a with
    | none => True
    | some v => qrlocalPrivateOwner p v=a ∧
        qrPrivateUnique2039 plan.leaderCol plan.support (qrLocalGroupCell2039 p) g v

instance (g:G) (a:A) : Decidable (qrGroupAssignedAt2039 p plan ev g a) := by
  unfold qrGroupAssignedAt2039
  split <;> infer_instance

instance (g:G) (a:A) : Decidable (qrGroupPrivateAt2039 p plan ev g a) := by
  unfold qrGroupPrivateAt2039 qrPrivateUnique2039
  split <;> infer_instance

def qrGroupAssignedCheck2039 : Prop := ∀g a,qrGroupAssignedAt2039 p plan ev g a

def qrGroupPrivateCheck2039 : Prop := ∀g a,qrGroupPrivateAt2039 p plan ev g a

def qrGroupLastCheck2039 : Prop :=
  ∀ g a, ev.lastRow g a=true → a∈plan.support g ∧
    ∀ v∈plan.support g, v≠a→ (ev.privateRow g v).isSome=true

def qrGroupTargetAt2039 (g:G) : Prop :=
  match ev.targetPrivate g with
    | none => True
    | some v => ((qrlt p).marked=1 ∧ (qrlocalPrivateOwner p v).val=qrlCp p) ∧
        qrPrivateUnique2039 plan.leaderCol plan.support (qrLocalGroupCell2039 p) g v

instance (g:G) : Decidable (qrGroupTargetAt2039 p plan ev g) := by
  unfold qrGroupTargetAt2039 qrPrivateUnique2039
  split <;> infer_instance

def qrGroupTargetCheck2039 : Prop := ∀g,qrGroupTargetAt2039 p plan ev g

def qrGroupCoverCheck2039 : Prop :=
  ∀ g (d:A×Bt), d∈plan.good g →
    (ev.assigned g d.1).isSome=true ∨
    (ev.privateRow g d.1).isSome=true ∨
    ev.lastRow g d.1=true ∨
    (d.2.val=0 ∧ (ev.targetPrivate g).isSome=true)

def QRGroupEvidenceOK2039 : Prop :=
  qrlsame p=false ∧ qrlU p+plan.ng=qrlNo p ∧
  (∀ u g,plan.assign u=some g→qrlocalFreeB p u=plan.leaderCol g) ∧
  (∀ u g,qrlocalFreeB p u=plan.leaderCol g→qrlocalFreeA p u∉plan.support g) ∧
  (∀g,(qrGroupPlanOutside2039 p plan g).card≤qrlNr p) ∧
  qrGroupAssignedCheck2039 p plan ev ∧ qrGroupPrivateCheck2039 p plan ev ∧
  qrGroupLastCheck2039 p plan ev ∧ qrGroupTargetCheck2039 p plan ev ∧
  qrGroupCoverCheck2039 p plan ev

instance : Decidable (QRGroupEvidenceOK2039 p plan ev) := by
  unfold QRGroupEvidenceOK2039 qrGroupAssignedCheck2039 qrGroupPrivateCheck2039
    qrGroupLastCheck2039 qrGroupTargetCheck2039 qrGroupCoverCheck2039
  infer_instance

/-- A checked row-private label gives exactly the private availability
    premise used in the actual source projection theorem. -/
theorem qrGroupPrivateEvidence2039 (hp:qrGroupPrivateCheck2039 p plan ev)
    (g:G) (a:A) (ha:(ev.privateRow g a).isSome=true):
    qrPrivateAvailableRow2039 plan.leaderCol plan.support (qrLocalGroupCell2039 p)
      (qrlocalPrivateOwner p) g a := by
  have h:=hp g a
  unfold qrGroupPrivateAt2039 at h
  cases he:ev.privateRow g a with
  | none => simp [he] at ha
  | some v =>
    rw [he] at h
    exact ⟨v,h.1,h.2⟩

theorem qrGroupEvidenceImpliesPlanOK2039 (h:QRGroupEvidenceOK2039 p plan ev):
    QRGroupPlanOK2039 p plan := by
  obtain ⟨hs,hcount,ha,hd,hcap,hassigned,hprivate,hlast,htarget,hcover⟩:=h
  refine ⟨hs,hcount,ha,hd,hcap,?_⟩
  intro g d hm
  rcases hcover g d hm with h|h|h|⟨hb,h⟩
  · left
    have hA:=hassigned g d.1
    unfold qrGroupAssignedAt2039 at hA
    cases he:ev.assigned g d.1 with
    | none => simp [he] at h
    | some u =>
      rw [he] at hA
      exact ⟨u,hA.1,hA.2⟩
  · right;left
    exact qrGroupPrivateEvidence2039 p plan ev hprivate g d.1 h
  · right;right;left
    have hL:=hlast g d.1 h
    refine ⟨hL.1,?_⟩
    intro v hv ne
    exact qrGroupPrivateEvidence2039 p plan ev hprivate g v (hL.2 v hv ne)
  · right;right;right
    have hT:=htarget g
    unfold qrGroupTargetAt2039 at hT
    cases he:ev.targetPrivate g with
    | none => simp [he] at h
    | some v =>
      rw [he] at hT
      let z:Q:=⟨v,hT.1⟩
      refine ⟨z,?_,hT.2⟩
      apply Fin.ext
      exact hb.symm

theorem qrGroupEvidenceSound2039 (h:QRGroupEvidenceOK2039 p plan ev):
    QRLocalWitness2039 p :=
  qrDistinctPlanSound2039 p plan (qrGroupEvidenceImpliesPlanOK2039 p plan ev h)

#print axioms qrGroupPrivateEvidence2039
#print axioms qrGroupEvidenceImpliesPlanOK2039
#print axioms qrGroupEvidenceSound2039
end
end RectangularH3.FAOriginalQR2039
