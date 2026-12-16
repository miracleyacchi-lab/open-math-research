import FourOwnerOddLabels

namespace RectangularH3.FourOwner
open scoped BigOperators
noncomputable section

/-- Complete exact plan for the odd first-gap branch. A named pair of
donors has one derivative per label, with colors choosing legitimate
receivers. The later geometric rank theorem must still realize it. -/
structure OddGate (a b c r : ℕ) where
  m : ℕ
  l : ℕ
  p : ℕ
  ownerSlots : 4*l≤a
  m_ge : 4≤m
  l_ge : 1≤l
  b_eq : b=2*m+1
  c_eq : c=2*m+a
  r_eq : r=a*m+(a-l)
  owner_total : (∑ g, oddOwners ownerSlots m g) = (r:ℤ)
  owner_legitimate : ∀ g, 0<oddOwners ownerSlots m g ∧ oddOwners ownerSlots m g<b
  third_room : ∀ g, 0<(c:ℤ)-oddOwners ownerSlots m g-
    oddOwners ownerSlots m ((finRotate a).symm g)
  charge_second : (p:ℤ)=max 0 ((m:ℤ)-((a:ℤ)-l)+1)
  waste_second : l+p+2≤m+1
  firstSplit : FirstLabels m ≃ Fin (m+1)
  secondSplit : SecondLabels m l p ≃ Fin (m+1)

def odd_gate {a b c : ℕ} (hs : Strict a b c) (hc : c=L a b+1)
    (hb : b%2=1) (hw : (a-1)*(2*a-4+1)<2*b) :
    OddGate a b c (expected a b c) := by
  have O := odd_first_counts hs hc hb hw
  let m := b/2
  let l := a/4
  let h := a-l
  let p := (m+1)-h
  have hm : 4≤m := by dsimp [m]; have := O.lower; omega
  have hl : 1≤l := by dsimp [l]; have := hs.first; omega
  have ha : 4*l≤a := by dsimp [l]; omega
  have P := O.plan
  change (b:ℤ)=2*(m:ℤ)+1 ∧ (c:ℤ)=2*(m:ℤ)+a ∧
    (expected a b c:ℤ)=a*(m:ℤ)+((a:ℤ)-l) ∧ OddFirstPlan a m ((a:ℤ)-l) l at P
  obtain ⟨hb',hc',hr',P⟩ := P
  have hp : (p:ℤ)=max 0 ((m:ℤ)-((a:ℤ)-l)+1) := by dsimp [p,h]; omega
  have hw' : l+p+2≤m+1 := by
    have H := P.second_sender_two_waste
    rw [← hp] at H
    omega
  refine ⟨m,l,p,ha,hm,hl,by exact_mod_cast hb',by exact_mod_cast hc',by omega,?_,?_,?_,hp,hw',
    firstSplit m,secondSplit (by omega)⟩
  · rw [sum_odd_owners]
    omega
  · intro g
    by_cases hg : Low ha g
    · unfold oddOwners
      rw [oddBits_low ha hg]
      omega
    · unfold oddOwners
      rw [oddBits_high ha hg]
      omega
  · intro g
    have H (k : Fin a) : oddOwners ha m k≤(m:ℤ)+1 := by
      unfold oddOwners
      by_cases hk : Low ha k
      · rw [oddBits_low ha hk]
        omega
      · rw [oddBits_high ha hk]
    have H₁ := H g
    have H₂ := H ((finRotate a).symm g)
    have H₃ := hs.first
    omega

#print axioms odd_gate
end
end RectangularH3.FourOwner
