import G29Small67Address
import G29Small67Allowed

namespace RectangularH3.External.G29.Small67
open RectangularH3.Packet FullPairRoles Matrix
noncomputable section
set_option maxRecDepth 16000

abbrev OwnerId := Fin 2
def ownerLabel (i : OwnerId) : Fin 608 := ⟨i.val+6,by have := i.isLt; omega⟩
def ownerAxis (i : OwnerId) : Fin 75 := sideAxis i
def ownerCoord (i : OwnerId) : Nat := i.val

theorem ownerCoord_bound (i : OwnerId) : ownerCoord i < 2 := i.isLt

theorem label_owner : ∀ i : OwnerId, owner (ownerLabel i)=ownerAxis i := by decide +kernel

private theorem ownerX_exact : ∀ (i : OwnerId) (p : Fin 25),
    evalTape xTape (ownerLabel i) p.val = (if i.val=p.val then 1 else 0) := by decide +kernel
private theorem ownerY_exact : ∀ (i : OwnerId) (p : Fin 47),
    evalTape yTape (ownerLabel i) p.val = (if i.val=p.val then 1 else 0) := by decide +kernel

theorem ownX (i : OwnerId) :
    xWitness (ownerLabel i) = axis (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 25) := by
  funext p
  simp [xWitness,ownerX_exact,axis,ownerCoord,Fin.ext_iff]

theorem ownY (i : OwnerId) :
    yWitness (ownerLabel i) = axis (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 47) := by
  funext p
  simp [yWitness,ownerY_exact,axis,ownerCoord,Fin.ext_iff]

def sideOfPhys01 (p : Phys01) : Fin 2 :=
  ⟨p.2.2.val.val-6,by
    have h := congrArg Fin.val p.2.2.property
    change p.2.2.val.val/2=3 at h
    omega⟩

theorem real_sideAxis (p : Phys01) : sideAxis (sideOfPhys01 p) = p.2.2.val := by
  apply Fin.ext
  have h := congrArg Fin.val p.2.2.property
  change p.2.2.val.val/2=3 at h
  change p.2.2.val.val-6+6=p.2.2.val.val
  omega

theorem toPhys_surj_keep (p : Phys01)
    (hu : ownerKeep (sideOfPhys01 p) p.1.val) (hv : ownerKeep (sideOfPhys01 p) p.2.1.val) :
    ∃ i, toPhys i = p := by
  refine ⟨encoded (sideOfPhys01 p) p.1.val p.2.1.val,?_⟩
  rw [toPhys_encoded p.1.isLt p.2.1.isLt hu hv]
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (real_sideAxis p)))

theorem ownerCoord_exists (s : Fin 2) (v : Nat) (h : ¬ ownerKeep s v) :
    ∃ i : OwnerId, ownerAxis i = sideAxis s ∧ ownerCoord i=v := by
  exact ⟨s,rfl,(not_not.mp h).symm⟩

abbrev Arm01 := (OwnerId × Fin 25) ⊕ (OwnerId × Fin 47)
abbrev Col01 := Fin 2208 ⊕ Arm01

def fullRows01 : Col01 → WideRow 608 25 47 75
  | .inl j => pointRows j
  | .inr (.inl (i,u)) => ((.inr u,.inl (ownerLabel i)),axis (ownerAxis i))
  | .inr (.inr (i,v)) => ((.inl (ownerLabel i),.inr v),axis (ownerAxis i))

theorem fullRows01_allowed (j : Col01) : WideBlockAllowed owner originalRoster exp01 (fullRows01 j) := by
  rcases j with j|(⟨i,u⟩|⟨i,v⟩)
  · exact pointRows_allowed j
  · change WideBlockAllowed owner originalRoster exp01 ((.inr u,.inl (ownerLabel i)),axis (ownerAxis i))
    rw [← label_owner i]
    exact .first _ _
  · change WideBlockAllowed owner originalRoster exp01 ((.inl (ownerLabel i),.inr v),axis (ownerAxis i))
    rw [← label_owner i]
    exact .second _ _

private theorem ownerAxis_group : ∀ i : OwnerId, classify (ownerAxis i)=3 := by decide +kernel
private theorem ownerAxis_support (i : OwnerId) (k : Fin 75) (h : classify k ≠ 3) :
    axis (ownerAxis i) k=0 := by
  have hne : ownerAxis i≠k := fun e => h (e ▸ ownerAxis_group i)
  simp [axis,hne]

theorem fullRows01_support (j : Col01) (k : Fin 75) (h : classify k ≠ 3) :
    (fullRows01 j).2 k=0 := by
  rcases j with j|(⟨i,u⟩|⟨i,v⟩)
  · exact pointRows_support j k h
  · exact ownerAxis_support i k h
  · exact ownerAxis_support i k h

#print axioms ownX
#print axioms ownY
#print axioms fullRows01_allowed
#print axioms fullRows01_support
end
end RectangularH3.External.G29.Small67
