import TwoPole
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open DenseSupportWitness OrderedPathWitness
open scoped Nat
set_option maxHeartbeats 1500000

def Reversed (b c r : ℕ) : Prop :=
  5*b<3*r ∧ 4*r<7*b ∧ 3*r<4*c ∧ 5*c<4*r ∧ 12*b≤7*r ∧
    Gate (2*b-r) (3*r-5*b) (r-c) (4*c-3*r)

theorem reverse_bound (b c : ℕ)
    (h : Reversed b c (expected b c)) : BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  obtain ⟨hx,hy,hz,hw,hcut,gate⟩ := h
  have h₁ : r=5*a+2*g := by omega
  have h₂ : b=3*a+g := by omega
  have h₃ : r=4*u+d := by omega
  have h₄ : c=3*u+d := by omega
  have hcap : a*d ≤ g*u+r := by
    have he : (5*a+2*g)*(3*u+d)+(4*u+d)*(3*a+g)+a*d =
        3*(3*a+g)*(3*u+d)+g*u := by ring
    rw [← h₁,← h₂,← h₃,← h₄] at he
    have h : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
    nlinarith only [he,h]
  apply bounded_of_complex
  apply full_owner_witness
  apply JointWitness.of_slot_data a g u d b c r r le_rfl h₁ h₂ h₃ h₄
  exact two_poles (by omega) (by omega) (by omega) (by omega) (by omega) (h₃ ▸ hcap) gate

theorem family (t : ℕ) (ht : 0<t) :
    BoundedWitness (21*t) (28*t) (expected (21*t) (28*t)) := by
  have he : expected (21*t) (28*t)=36*t := by
    change 3*(21*t)*(28*t) ⌈/⌉ (3+21*t+28*t-2)=36*t
    have hp : 0<3+21*t+28*t-2 := by omega
    have hq : 3+21*t+28*t-2=49*t+1 := by omega
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul hp).mpr
      rw [hq]
      nlinarith
    · by_contra! hn
      have h₁ := (ceilDiv_le_iff_le_mul hp).mp
        (le_refl (3*(21*t)*(28*t) ⌈/⌉ (3+21*t+28*t-2)))
      have h₂ := Nat.mul_le_mul_right (3+21*t+28*t-2)
        (show 3*(21*t)*(28*t) ⌈/⌉ (3+21*t+28*t-2)+1 ≤ 36*t from hn)
      rw [hq] at h₁ h₂
      nlinarith only [ht,h₁,h₂]
  apply reverse_bound
  rw [he]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [show 2*(21*t)-36*t=6*t by omega,show 3*(36*t)-5*(21*t)=3*t by omega,
    show 36*t-28*t=8*t by omega,show 4*(28*t)-3*(36*t)=4*t by omega]
  left
  constructor
  · exact le_of_eq (by ring)
  · rw [Nat.gcd_eq_right (show 3*t ∣ 6*t from ⟨2,by ring⟩)]
    omega

def ResidualZero : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
  let r := expected b c
  5*b<3*r → 4*r<7*b → 3*r<4*c → 5*c<4*r →
  r < (7*b-4*r)*(4*c-3*r) → ¬ Reversed b c r → BoundedWitness b c r

theorem reduced_iff :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 ↔
    ResidualZero ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  rw [original_iff]
  apply and_congr_left
  intro _
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ _
    exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅
    by_cases hr : Reversed b c r
    · exact reverse_bound b c hr
    · exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅ hr
#print axioms reverse_bound
#print axioms family
#print axioms reduced_iff
end ResearchVerification.Friedland.RectH2.FourierPoles
