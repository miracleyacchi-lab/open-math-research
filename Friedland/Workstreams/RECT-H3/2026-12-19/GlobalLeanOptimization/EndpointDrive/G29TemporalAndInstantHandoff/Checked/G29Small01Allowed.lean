import G29Small01Literal
import G29FullWidth33Endpoint

namespace RectangularH3.External.G29.Small01
open RectangularH3.Packet FullPairRoles
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def sideMask (j : Fin 2208) : Nat :=
  (if actives j 0 then 2^0 else 0) ||| (if actives j 1 then 2^1 else 0)

def classifyAllowed (j : Fin 2208) : Prop :=
  (lLabel j=rLabel j ∧ ((actives j 0=true ∧ actives j 1=false) ∨
                         (actives j 0=false ∧ actives j 1=true))) ∨
  (owner (lLabel j)=owner (rLabel j) ∧ (lLabel j).val<(rLabel j).val ∧
    originalRosterMask (lLabel j)=sideMask j) ∨
  (owner (rLabel j)=owner (lLabel j) ∧ (rLabel j).val<(lLabel j).val ∧
    originalRosterMask (rLabel j)=sideMask j)

instance (j : Fin 2208) : Decidable (classifyAllowed j) := by
  unfold classifyAllowed
  infer_instance

theorem checked_allowed : ∀ j, classifyAllowed j := by decide +kernel

theorem axis_zWitnessAlong0 (j : Fin 2208) (h₀ : actives j 0=true) (h₁ : actives j 1=false) :
    zWitness j = axis 0 := by
  funext k
  by_cases hk : k=0
  · subst k
    simp [zWitness,axis,h₀]
  · have h8 : (0 : Fin 75) ≠ k := Ne.symm hk
    by_cases hk' : k=1
    · subst k
      simp [zWitness,axis,hk,h8,h₁]
    · simp [zWitness,axis,hk,h8,hk']

theorem axis_zWitnessAlong1 (j : Fin 2208) (h₀ : actives j 0=false) (h₁ : actives j 1=true) :
    zWitness j = axis 1 := by
  funext k
  by_cases hk : k=1
  · subst k
    have h8 : (1 : Fin 75) ≠ 0 := by decide
    simp [zWitness,axis,h8,h₁]
  · have h9 : (1 : Fin 75) ≠ k := Ne.symm hk
    by_cases hk' : k=0
    · subst k
      simp [zWitness,axis,h9,h₀]
    · simp [zWitness,axis,hk,h9,hk']

theorem originalRoster_zWitness (i : Fin 608) (j : Fin 2208)
    (h : originalRosterMask i=sideMask j) : originalRoster i = zWitness j := by
  funext k
  unfold originalRoster
  rw [h]
  unfold sideMask zWitness
  rw [Nat.testBit_or]
  have hbit (b : Bool) (k₀ : Nat) :
      (if b then 2^k₀ else 0).testBit k.val = (b && decide (k₀=k.val)) := by
    cases b
    · simp
    · exact Nat.testBit_two_pow
  rw [hbit,hbit]
  have h8 : (0=k.val) ↔ k=(0 : Fin 75) :=
    ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
  have h9 : (1=k.val) ↔ k=(1 : Fin 75) :=
    ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
  by_cases e₀ : k=(0 : Fin 75)
  · simp [e₀]
  · by_cases e₁ : k=(1 : Fin 75)
    · simp [e₁]
    · simp [h8,h9,e₀,e₁]

theorem pointRows_allowed (j : Fin 2208) :
    WideBlockAllowed owner originalRoster exp01 (pointRows j) := by
  unfold pointRows
  rcases checked_allowed j with ⟨h,h₀|h₁⟩|⟨ho,he,hm⟩|⟨ho,he,hm⟩
  · rw [h,axis_zWitnessAlong0 _ h₀.1 h₀.2]; exact .radial _ _
  · rw [h,axis_zWitnessAlong1 _ h₁.1 h₁.2]; exact .radial _ _
  · rw [← originalRoster_zWitness _ _ hm]; exact .cross _ _ ho (Nat.succ_lt_succ he)
  · rw [← originalRoster_zWitness _ _ hm]; exact .transpose _ _ ho (Nat.succ_lt_succ he)

theorem pointRows_support (j : Fin 2208) (k : Fin 75) (h : classify k ≠ 0) :
    (pointRows j).2 k=0 := by
  have he₀ : k ≠ (0 : Fin 75) := fun hk => h (hk.symm ▸ rfl)
  have he₁ : k ≠ (1 : Fin 75) := fun hk => h (hk.symm ▸ rfl)
  simp [pointRows,zWitness,he₀,he₁]

#print axioms checked_allowed
#print axioms pointRows_allowed
#print axioms pointRows_support
end
end RectangularH3.External.G29.Small01
