import G29Mixed89Address
import G29Mixed89Allowed

namespace RectangularH3.External.G29.Mixed89
open RectangularH3.Packet FullPairRoles Matrix
noncomputable section
set_option maxRecDepth 16000

abbrev OwnerId := Fin 6 ⊕ Fin 9

def ownerLabel : OwnerId → Fin 608 := Sum.elim owner8 owner9
def ownerAxis : OwnerId → Fin 75 := Sum.elim (fun _ => 8) (fun _ => 9)
def ownerCoord : OwnerId → Nat := Sum.elim (fun i => i.val) (fun i => 6+i.val)

theorem ownerCoord_bound (i : OwnerId) : ownerCoord i < 15 := by
  rcases i with j|j
  · change j.val<15
    have := j.isLt
    omega
  · change 6+j.val<15
    have := j.isLt
    omega

theorem label_owner : ∀ i : OwnerId, owner (ownerLabel i)=ownerAxis i := by decide +kernel

theorem ownX (i : OwnerId) :
    xWitness (ownerLabel i) = axis (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 25) := by
  have hc : xAxes (ownerLabel i)=[ownerCoord i] := by
    cases i with
    | inl j => exact (own8_axes j).1
    | inr j => exact (own9_axes j).1
  funext p
  simp [xWitness,hc,axis,Fin.ext_iff,eq_comm]

theorem ownY (i : OwnerId) :
    yWitness (ownerLabel i) = axis (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 47) := by
  have hc : yAxes (ownerLabel i)=[ownerCoord i] := by
    cases i with
    | inl j => exact (own8_axes j).2
    | inr j => exact (own9_axes j).2
  funext p
  simp [yWitness,hc,axis,Fin.ext_iff,eq_comm]

def sideOfPhys89 (p : Phys89) : Fin 2 :=
  ⟨p.2.2.val.val-8,by
    have h := congrArg Fin.val p.2.2.property
    change p.2.2.val.val/2=4 at h
    omega⟩

theorem real_sideAxis (p : Phys89) : sideAxis (sideOfPhys89 p) = p.2.2.val := by
  apply Fin.ext
  have h := congrArg Fin.val p.2.2.property
  change p.2.2.val.val/2=4 at h
  change p.2.2.val.val-8+8=p.2.2.val.val
  omega

theorem toPhys_surj_keep (p : Phys89)
    (hu : ownerKeep (sideOfPhys89 p) p.1.val) (hv : ownerKeep (sideOfPhys89 p) p.2.1.val) :
    ∃ i, toPhys i = p := by
  refine ⟨encoded (sideOfPhys89 p) p.1.val p.2.1.val,?_⟩
  rw [toPhys_encoded p.1.isLt p.2.1.isLt hu hv]
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (real_sideAxis p)))

theorem ownerCoord_exists (s : Fin 2) (v : Nat) (h : ¬ ownerKeep s v) :
    ∃ i : OwnerId, ownerAxis i = sideAxis s ∧ ownerCoord i=v := by
  rcases side_cases s with h₀|h₁
  · subst s
    have hv : v<6 := by simpa [ownerKeep] using h
    exact ⟨.inl ⟨v,hv⟩,rfl,rfl⟩
  · subst s
    have he : (1 : Fin 2) ≠ 0 := by decide
    simp only [ownerKeep,he,if_false,not_or] at h
    let j : Fin 9 := ⟨v-6,by omega⟩
    refine ⟨.inr j,rfl,?_⟩
    change 6+(v-6)=v
    omega

abbrev Arm89 := (OwnerId × Fin 25) ⊕ (OwnerId × Fin 47)
abbrev Col89 := Fin 1387 ⊕ Arm89

def fullRows89 : Col89 → WideRow 608 25 47 75
  | .inl j => pointRows j
  | .inr (.inl (i,u)) => ((.inr u,.inl (ownerLabel i)),axis (ownerAxis i))
  | .inr (.inr (i,v)) => ((.inl (ownerLabel i),.inr v),axis (ownerAxis i))

theorem fullRows89_allowed (j : Col89) : WideBlockAllowed owner originalRoster exp01 (fullRows89 j) := by
  rcases j with j|(⟨i,u⟩|⟨i,v⟩)
  · exact pointRows_allowed j
  · change WideBlockAllowed owner originalRoster exp01 ((.inr u,.inl (ownerLabel i)),axis (ownerAxis i))
    rw [← label_owner i]
    exact .first _ _
  · change WideBlockAllowed owner originalRoster exp01 ((.inl (ownerLabel i),.inr v),axis (ownerAxis i))
    rw [← label_owner i]
    exact .second _ _

private theorem ownerAxis_group : ∀ i : OwnerId, classify (ownerAxis i)=4 := by decide +kernel
private theorem ownerAxis_support (i : OwnerId) (k : Fin 75) (h : classify k ≠ 4) :
    axis (ownerAxis i) k=0 := by
  have hne : ownerAxis i≠k := fun e => h (e ▸ ownerAxis_group i)
  simp [axis,hne]

theorem fullRows89_support (j : Col89) (k : Fin 75) (h : classify k ≠ 4) :
    (fullRows89 j).2 k=0 := by
  rcases j with j|(⟨i,u⟩|⟨i,v⟩)
  · exact pointRows_support j k h
  · exact ownerAxis_support i k h
  · exact ownerAxis_support i k h

#print axioms ownX
#print axioms ownY
#print axioms fullRows89_allowed
#print axioms fullRows89_support
end
end RectangularH3.External.G29.Mixed89
