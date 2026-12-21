import G29Small67AllowedRange00
import G29Small67AllowedRange01
import G29Small67AllowedRange02
import G29Small67AllowedRange03
import G29Small67AllowedRange04
import G29Small67AllowedRange05
import G29Small67AllowedRange06
import G29Small67AllowedRange07
import G29Small67AllowedRange08
import G29Small67AllowedRange09
import G29Small67AllowedRange10
import G29Small67AllowedRange11

namespace RectangularH3.External.G29.Small67
open RectangularH3.Packet FullPairRoles
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

theorem checked_allowed : ∀ j, classifyAllowed j := by
  intro j
  by_cases h0 : j.val < 192
  · exact checked_allowed_of_range 0 192 checked_allowed_range_0 j (by omega) h0
  by_cases h1 : j.val < 384
  · exact checked_allowed_of_range 192 192 checked_allowed_range_1 j (by omega) h1
  by_cases h2 : j.val < 576
  · exact checked_allowed_of_range 384 192 checked_allowed_range_2 j (by omega) h2
  by_cases h3 : j.val < 768
  · exact checked_allowed_of_range 576 192 checked_allowed_range_3 j (by omega) h3
  by_cases h4 : j.val < 960
  · exact checked_allowed_of_range 768 192 checked_allowed_range_4 j (by omega) h4
  by_cases h5 : j.val < 1152
  · exact checked_allowed_of_range 960 192 checked_allowed_range_5 j (by omega) h5
  by_cases h6 : j.val < 1344
  · exact checked_allowed_of_range 1152 192 checked_allowed_range_6 j (by omega) h6
  by_cases h7 : j.val < 1536
  · exact checked_allowed_of_range 1344 192 checked_allowed_range_7 j (by omega) h7
  by_cases h8 : j.val < 1728
  · exact checked_allowed_of_range 1536 192 checked_allowed_range_8 j (by omega) h8
  by_cases h9 : j.val < 1920
  · exact checked_allowed_of_range 1728 192 checked_allowed_range_9 j (by omega) h9
  by_cases h10 : j.val < 2112
  · exact checked_allowed_of_range 1920 192 checked_allowed_range_10 j (by omega) h10
  exact checked_allowed_of_range 2112 96 checked_allowed_range_11 j (by omega) j.isLt

theorem axis_zWitnessAlong0 (j : Fin 2208) (h₀ : actives j 0=true) (h₁ : actives j 1=false) :
    zWitness j = axis 6 := by
  funext k
  by_cases hk : k=6
  · subst k
    simp [zWitness,axis,h₀]
  · have h8 : (6 : Fin 75) ≠ k := Ne.symm hk
    by_cases hk' : k=7
    · subst k
      simp [zWitness,axis,hk,h8,h₁]
    · simp [zWitness,axis,hk,h8,hk']

theorem axis_zWitnessAlong1 (j : Fin 2208) (h₀ : actives j 0=false) (h₁ : actives j 1=true) :
    zWitness j = axis 7 := by
  funext k
  by_cases hk : k=7
  · subst k
    have h8 : (7 : Fin 75) ≠ 6 := by decide
    simp [zWitness,axis,h8,h₁]
  · have h9 : (7 : Fin 75) ≠ k := Ne.symm hk
    by_cases hk' : k=6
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
  have h8 : (6=k.val) ↔ k=(6 : Fin 75) :=
    ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
  have h9 : (7=k.val) ↔ k=(7 : Fin 75) :=
    ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
  by_cases e₀ : k=(6 : Fin 75)
  · simp [e₀]
  · by_cases e₁ : k=(7 : Fin 75)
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

theorem pointRows_support (j : Fin 2208) (k : Fin 75) (h : classify k ≠ 3) :
    (pointRows j).2 k=0 := by
  have he₀ : k ≠ (6 : Fin 75) := fun hk => h (hk.symm ▸ rfl)
  have he₁ : k ≠ (7 : Fin 75) := fun hk => h (hk.symm ▸ rfl)
  simp [pointRows,zWitness,he₀,he₁]

#print axioms checked_allowed
#print axioms pointRows_allowed
#print axioms pointRows_support
end
end RectangularH3.External.G29.Small67
