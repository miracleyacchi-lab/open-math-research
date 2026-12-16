import WordMovement31

/-! An explicit owner cutoff directly from the verified word bound.
    The incidence-rank test is a different condition; this module
    certifies only that the required number of independent local slots
    is available, with exact slack and no asymptotic rounding. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M p q : ℕ}

def selected32 (a b : ℕ) := min a ((b+1)/2)
def depth32 (a b M : ℕ) := min M (b-selected32 a b)
def excess32 (a b H M : ℕ) := selected32 a b * depth32 a b M - H

def SizeGate32 (a b c p : ℕ) : Prop :=
  p ≤ a ∧ expected a b c ≤ p*(c+1-L a b) ∧ deficit a b c ≤ p*(b-p)

def LongGate32 (a b c : ℕ) : Prop :=
  3*L a b ≤ c ∨ (4*a ≤ 3*b ∧ 2*L a b ≤ c) ∨
  (2*a ≤ b ∧ L a b+b ≤ c+1)

theorem deficit_scale32 (hs : Strict a b c) (hq : q*L a b ≤ L a b+c) :
    q*deficit a b c ≤ a*b := by
  let r := expected a b c
  let E := deficit a b c
  have ha := hs.first
  have hL : 0 < L a b := by unfold L;omega
  have he : E+r = a*b := Nat.sub_add_cancel (expected_pos_lt_product hs).2.le
  have h₀ : a*b*c ≤ (L a b+c)*r := by
    rw [show L a b+c = a+b+c-2 by unfold L;omega]
    exact (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl
  have h₁ : E*(L a b+c) + r*(L a b+c) = a*b*L a b + a*b*c := by
    rw [← Nat.add_mul, he,Nat.mul_add]
  rw [Nat.mul_comm (L a b+c) r] at h₀
  change q*E ≤ a*b
  apply Nat.le_of_mul_le_mul_right _ hL
  rw [Nat.mul_comm q E,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left E hq).trans (by omega)

theorem size_wide32 (hs : Strict a b c) (hb : 2*a ≤ b) (hc : L a b+b ≤ c+1) :
    SizeGate32 a b c (selected32 a b) := by
  have ha := hs.first
  have hL : 0 < L a b := by unfold L;omega
  rw [show selected32 a b = a by unfold selected32;omega]
  refine ⟨le_rfl,(expected_pos_lt_product hs).2.le.trans
    (Nat.mul_le_mul_left a (by omega)),?_⟩
  have he := deficit_scale32 (q := 2) hs (by omega)
  have h := Nat.mul_le_mul_left a (show b ≤ (b-a)+(b-a) by omega)
  rw [Nat.mul_add] at h
  omega

theorem size_half32 (hs : Strict a b c) (hb : b ≤ 2*a)
    (hc : L a b+2*a ≤ c+1) (he : 4*deficit a b c ≤ b*b) :
    SizeGate32 a b c (selected32 a b) := by
  let t := (b+1)/2
  have ht : selected32 a b = t := by unfold selected32 t;omega
  rw [ht]
  have ht₁ : b ≤ 2*t := by unfold t;omega
  have ht₂ : 2*t ≤ b+1 := by unfold t;omega
  refine ⟨by omega,?_,?_⟩
  · calc
      expected a b c ≤ a*b := (expected_pos_lt_product hs).2.le
      _ ≤ a*(2*t) := Nat.mul_le_mul_left a ht₁
      _ = t*(2*a) := by ring
      _ ≤ t*(c+1-L a b) := Nat.mul_le_mul_left t (by omega)
  · have h : b*b ≤ 4*(t*(b-t))+1 := by
      rcases (show b = 2*t ∨ b+1 = 2*t by omega) with h|h
      · have e : b-t = t := by omega
        rw [e,h,show 2*t*(2*t) = 4*(t*t) by ring]
        omega
      · have e : t = (b-t)+1 := by omega
        have e' : b = 2*(b-t)+1 := by omega
        let k := b-t
        change b*b ≤ 4*(t*k)+1
        change t = k+1 at e
        change b = 2*k+1 at e'
        rw [e,e']
        exact le_of_eq (by ring)
    omega

theorem size_gate32 (hs : Strict a b c) (hc : LongGate32 a b c) :
    SizeGate32 a b c (selected32 a b) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hL : L a b = a+b-2 := rfl
  unfold LongGate32 at hc
  by_cases hw : 2*a ≤ b
  · exact size_wide32 hs hw (by omega)
  apply size_half32 hs (by omega) (by omega)
  rcases hc with h|⟨h,h'⟩|h
  · exact (deficit_scale32 (q := 4) hs (by omega)).trans (Nat.mul_le_mul_right b hb)
  · have he := deficit_scale32 (q := 3) hs (by omega)
    have hm := Nat.mul_le_mul_right b h
    rw [Nat.mul_assoc,Nat.mul_assoc 3] at hm
    omega
  · omega

theorem enough_slots32 (hs : Strict a b c) (h : WordWindow31 a b c H M)
    (hg : SizeGate32 a b c p) : H < p * min M (b-p) := by
  obtain ⟨_,hE,hM,_,hML,hcharge⟩ := h
  obtain ⟨_,hp,hcap⟩ := hg
  have hL : L a b ≤ c := by
    have hr := (expected_pos_lt_product hs).1
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at hp
    omega
  have hcost : expected a b c ≤ p * (c-(L a b-M)) :=
    hp.trans (Nat.mul_le_mul_left p (by omega))
  have h₁ : H * (c-(L a b-M)) < expected a b c * M := by
    have h₂ := Nat.mul_le_mul_left H (show L a b-M ≤ c by omega)
    rw [Nat.mul_sub,Nat.mul_comm H c]
    rw [Nat.mul_comm H c] at h₂
    omega
  have h₂ := h₁.trans_le (Nat.mul_le_mul_right M hcost)
  rw [show p*(c-(L a b-M))*M = p*M*(c-(L a b-M)) by ring] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  rcases le_total M (b-p) with hm|hm
  · rwa [min_eq_left hm]
  · rw [min_eq_right hm]
    exact hE.trans_le hcap

theorem word_route32 (hs : Strict a b c) (hc : LongGate32 a b c)
    (h : WordWindow31 a b c H M) :
    selected32 a b ≤ a ∧ selected32 a b + depth32 a b M ≤ b ∧ depth32 a b M ≤ M ∧
    0 < excess32 a b H M ∧ H+excess32 a b H M = selected32 a b * depth32 a b M := by
  have hg := size_gate32 hs hc
  have hp := hg.1
  have hb := hs.ordered₁
  have h₁ : H < selected32 a b * depth32 a b M := enough_slots32 hs h hg
  refine ⟨hp,?_,min_le_left _ _,Nat.sub_pos_of_lt h₁,Nat.add_sub_of_le h₁.le⟩
  unfold depth32
  omega

#print axioms deficit_scale32
#print axioms size_wide32
#print axioms size_half32
#print axioms size_gate32
#print axioms enough_slots32
#print axioms word_route32
end
end RectangularH3.FortyEight
