import ReverseRegion

namespace ResearchVerification.Friedland.RectH2.FourierPoles
open LocalParameters PartialTangent DenseSupportWitness
set_option maxHeartbeats 2200000

/-- An arithmetic check on the four parameters of one of the two local
formats in §6 of the unbalanced-chain manuscript. -/
def localTest (b T q p : ℕ) : Prop :=
  let a := A b q
  let g := G b q
  let u := B T p
  let d := D T p
  d≤0 ∨ u≤d ∨ (a-g)*d≤(p:ℤ) ∨ Gate a.toNat g.toNat u.toNat d.toNat

theorem partial_block (b T q p : ℕ) (h : NarrowChart b T q p) (ht : localTest b T q p) :
    Witness b T q p := by
  rcases classify h with hd|he|hl|hu
  · exact dense_gate b T q p h hd
  · exact UnequalFloorWitness.unequal_gate b T q p h he
  · exact aligned_gate b T q p h hl
  have hG := h.positive_G
  have ha₀ := h.positive_a0
  have h₃ := h.three_a0
  unfold a0 at ha₀ h₃
  have hD := hu.2.2.1
  have hB := hu.2.2.2
  unfold localTest at ht
  dsimp only at ht
  rcases ht with hh|hh|hh|gate
  · omega
  · omega
  · exact SelectedPole.local_fit b T q p h hu hh
  obtain ⟨hq,hb,hp,hT,he⟩ := signed_identities b T q p
  have hS := h.slack_nonneg
  let a := (A b q).toNat
  let g := (G b q).toNat
  let u := (B T p).toNat
  let d := (D T p).toNat
  have hcap : a*d ≤ g*u+p := by
    have hi : (a:ℤ)*d ≤ (g:ℤ)*u+p := by
      rw [show (a:ℤ)=A b q by omega,show (g:ℤ)=G b q by omega,
          show (u:ℤ)=B T p by omega,show (d:ℤ)=D T p by omega]
      omega
    exact_mod_cast hi
  have hp' : p=4*u+d := by omega
  apply JointWitness.of_slot_data a g u d b T q p h.owners_le (by omega) (by omega) hp' (by omega)
  exact two_poles (by omega) (by omega) (by omega) (by omega) (by omega)
    (hp' ▸ hcap) gate

def splitTest (b c : ℕ) : Prop :=
  let r := expected b c
  26*b<15*r ∧ 4*r<7*b ∧ localTest b (b+1) r (b+(2*b-r)) ∧
    localTest b (c-b-1) r (2*r-3*b)

theorem by_split (b c : ℕ) (hb : 5≤b) (hs : b<c) (hc : c<2*(b-1))
    (ht : splitTest b c) : BoundedWitness b c (expected b c) := by
  obtain ⟨hl,hr,ht₁,ht₂⟩ := ht
  obtain ⟨T₁,T₂,p₁,p₂,hT,hp,e₁,e₂,e₃,e₄,_,_,h₁,h₂⟩ :=
    NarrowStrip.split b c hb hs hc hl hr
  rw [← e₁,← e₃] at ht₁
  rw [← e₂,← e₄] at ht₂
  have l := partial_block _ _ _ _ h₁ ht₁
  have r := partial_block _ _ _ _ h₂ ht₂
  rw [← hp] at l r
  have h := SupportedGluing.two_blocks l r
  rw [hT,hp] at h
  exact bounded_of_complex h

theorem first_example : BoundedWitness 94 130 163 := by
  apply by_split 94 130 (by decide) (by decide) (by decide)
  unfold splitTest localTest Gate
  dsimp only
  decide +kernel

def OutsideSplit : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
  let r := expected b c
  5*b<3*r → 4*r<7*b → 3*r<4*c → 5*c<4*r →
  r < (7*b-4*r)*(4*c-3*r) → ¬ Reversed b c r → ¬ splitTest b c → BoundedWitness b c r

theorem after_split :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 ↔
    OutsideSplit ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  rw [reduced_iff]
  apply and_congr_left
  intro _
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆ _
    exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅ h₆
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆
    by_cases ht : splitTest b c
    · exact by_split b c hb (by omega) hc ht
    · exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅ h₆ ht

#print axioms partial_block
#print axioms by_split
#print axioms first_example
#print axioms after_split
end ResearchVerification.Friedland.RectH2.FourierPoles
