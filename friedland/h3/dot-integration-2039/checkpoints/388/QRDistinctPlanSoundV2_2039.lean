import QRDistinctGroupLocalWitnessV2_2039
import QRGroupAvailableUnitV2_2039

/- Compact finite source group plan. This finite gate checks only
   structural label incidence/coordinate availability and exact target
   complement capacities. It never computes or assumes rank. Soundness
   consumes the complete original local witness construction. -/
namespace RectangularH3.FAOriginalQR2039
open RectangularH3.FBOriginalV24
noncomputable section
variable (p:QRPairSpec2039)
local notation "A" => QRLA2039 p
local notation "Bs" => QRLBsrc2039 p
local notation "Bt" => QRLBdst2039 p
local notation "U" => QRLU2039 p
local notation "P" => QRLPrivate2039 p
local notation "Q" => {h:P // (qrlt p).marked=1 ∧ (qrlocalPrivateOwner p h).val=qrlCp p}

structure QRGroupPlanData2039 where
  ng : ℕ
  leaderCol : Fin ng→Bs
  support : Fin ng→Finset A
  assign : U→Option (Fin ng)
  good : Fin ng→Finset (A×Bt)

variable (plan:QRGroupPlanData2039 p)

def qrGroupPlanOutside2039 (g:Fin plan.ng):Finset (A×Bt):=
  Finset.univ.filter fun d=> d∉plan.good g ∧ ∀ i:Fin (qrlt p).marked,qrLocalTargetFixed2039 p i≠d

def QRGroupPlanOK2039 :Prop:=
  qrlsame p=false ∧ qrlU p+plan.ng=qrlNo p ∧
  (∀u g,plan.assign u=some g→qrlocalFreeB p u=plan.leaderCol g) ∧
  (∀u g,qrlocalFreeB p u=plan.leaderCol g→qrlocalFreeA p u∉plan.support g) ∧
  (∀g,(qrGroupPlanOutside2039 p plan g).card≤qrlNr p) ∧
  ∀g (d:A×Bt),d∈plan.good g→
    QRGroupAvailable2039 (qrlocalFreeA p) plan.leaderCol plan.support plan.assign
      (qrLocalGroupCell2039 p) (qrlocalPrivateOwner p) (fun q:Q=>q.val)
      (qrLocalGroupTarget2039 p) g d

instance :Decidable (QRGroupPlanOK2039 p plan):=by
  unfold QRGroupPlanOK2039 QRGroupAvailable2039 qrPrivateAvailableRow2039 qrPrivateUnique2039
  infer_instance

theorem qrGroupOutside_card2039 (g:Fin plan.ng):
    Nat.card {d:A×Bt // d∉plan.good g ∧ d∉Set.range (qrLocalTargetFixed2039 p)}=
      (qrGroupPlanOutside2039 p plan g).card := by
  classical
  have iff (d:A×Bt):d∉plan.good g ∧ d∉Set.range (qrLocalTargetFixed2039 p)↔
      d∈qrGroupPlanOutside2039 p plan g := by
    simp [qrGroupPlanOutside2039,Set.mem_range]
  let e:{d:A×Bt // d∉plan.good g ∧ d∉Set.range (qrLocalTargetFixed2039 p)}≃↥(qrGroupPlanOutside2039 p plan g):=
    ⟨fun d=>⟨d.val,(iff d.val).mp d.property⟩,
     fun d=>⟨d.val,(iff d.val).mpr d.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- The local witness theorem consumes only the finite structural gate.
    In particular no unverified original numeric rank bank condition is
    promoted to a proof of a mathematical local interpolation. -/
theorem qrDistinctPlanSound2039 (h:QRGroupPlanOK2039 p plan):QRLocalWitness2039 p := by
  classical
  obtain ⟨hs,hcount,ha,hd,hcap,hav⟩:=h
  let oe:U⊕Fin plan.ng≃QRLOsrc2039 p:=Fintype.equivOfCardEq (by
    simpa [Fintype.card_sum] using hcount)
  apply qrDistinctGroupLocalWitness2039 p hs oe plan.leaderCol plan.support plan.assign ha hd plan.good
  · intro g
    rw [qrGroupOutside_card2039 p plan g]
    exact hcap g
  · intro g d
    exact qrGroupAvailableUnit2039 (qrlocalFreeA p) (qrlocalFreeB p) plan.leaderCol
      plan.support plan.assign (qrLocalGroupCell2039 p) (qrlocalPrivateOwner p) (fun q:Q=>q.val)
      (qrLocalGroupTarget2039 p) ha (qrLocalPrivateNotFree2039 p) g d.val (hav g d.val d.property)

#print axioms qrGroupOutside_card2039
#print axioms qrDistinctPlanSound2039
end
end RectangularH3.FAOriginalQR2039
