import Early37DoubleCore

namespace RectangularH3.Middle37.Double
open Middle34
variable {b d R Q s : ℕ}

theorem wing (hd : 5≤d) (hb : d+3≤b) (hR : R+2*d=(d+1)*b)
    (hq : Q≤b+d) (hs : s≤d) (hs' : s≤Q) (hc : Q*d≤s*(b+d)) :
    Fits (d+2) b R Q (Q+s) := by
  by_cases h : b<2*d
  · have h₁ : 4*d≤(d+1)*d := Nat.mul_le_mul_right _ (by omega)
    have h₂ : d*3≤d*(b-d) := Nat.mul_le_mul_left _ (by omega)
    refine multiple (j:=1) (v:=b-d) hR (by omega) (by omega) (by omega) ?_ ?_ hs hs' hc
    · rw [Nat.mul_one];omega
    rw [Nat.add_mul,Nat.one_mul];omega
  let j := b/(2*d)
  have hj : 1≤j := Nat.div_pos (by omega) (by omega)
  have h₁ : d≤d*j := Nat.le_mul_of_pos_right _ hj
  have h₂ : d*j+d*j+b%(2*d)=b := by
    have ht := Nat.div_add_mod b (2*d)
    rw [Nat.mul_assoc, two_mul] at ht
    exact ht
  have h₃ : b%(2*d)<2*d := Nat.mod_lt _ (by omega)
  have h₄ : 6*(d*j)≤(d+1)*(d*j) := Nat.mul_le_mul_right _ (by omega)
  have h₅ := Nat.mul_le_mul_left (d+1) (show d*j≤b-d*j by omega)
  exact multiple (j:=j) (v:=b-d*j) hR (by omega) (by omega) (by omega)
    (by omega) (by omega) hs hs' hc

theorem square_high (hd : 5≤d) (hR : R+2*d=(d+1)*(d+2)) :
    Fits (d+2) (d+2) R (d+2+d) (d+2+d+d) := by
  have h := Nat.mul_le_mul_left (d+1) (show 3≤d-1 by omega)
  exact two (w:=3) (v:=d-1) (m:=3) (n:=d-1) hR (by omega) (by omega)
    (by omega) (by omega) (by omega) le_rfl (by omega) le_rfl le_rfl

theorem square_low (hd : 5≤d) (hR : R+2*d=(d+1)*(d+2))
    (hq : Q≤d+2) (hs : s≤d) (hs' : s≤Q) (hc : Q*d≤s*(d+2+d)) :
    Fits (d+2) (d+2) R Q (Q+s) := by
  have h := Nat.mul_le_mul_left (d+1) (show 2≤d by omega)
  exact multiple (j:=1) (v:=2) hR (by omega) (by omega) (by omega)
    (by rw [Nat.mul_one];omega) (by omega) hs hs' hc

theorem square (hd : 5≤d) (hR : R+2*d=(d+1)*(d+2))
    (hq : Q≤d+2+d) (hs : s≤d) (hs' : s≤Q) (hc : Q*d≤s*(d+2+d)) :
    Fits (d+2) (d+2) R Q (Q+s) := by
  induction Q using Nat.strongRecOn generalizing s with
  | ind Q ih =>
    by_cases H : Q≤d+2
    · exact square_low hd hR H hs hs' hc
    by_cases h : 2*s+2≤Q
    · have z := Nat.mul_le_mul_right d h
      have ht : (2*s+2)*d=2*(s*d)+2*d := by ring
      have hu : s*(d+2+d)=2*(s*d)+2*s := by ring
      have he : s=d := by omega
      rw [show Q=d+2+d by omega,he]
      exact square_high hd hR
    have hs₁ : (Q-2)*d≤(s-1)*(d+2+d) := by
      have z := Nat.mul_le_mul_right d (show Q≤2*s+1 by omega)
      have ht : (2*s+1)*d=2*(s*d)+d := by ring
      have hu : s*(d+2+d)=2*(s*d)+2*s := by ring
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
      omega
    have F := ih (Q-2) (by omega) (s:=s-1) (by omega) (by omega) (by omega) hs₁
    have G := square_low (Q:=2) (s:=1) hd hR (by omega) (by omega) (by omega) (by omega)
    have J := F.add G
    rwa [show Q-2+2=Q by omega,show Q-2+(s-1)+(2+1)=Q+s by omega] at J

theorem cell (hd : 5≤d) (hb : d+2≤b) (hR : R+2*d=(d+1)*b)
    (hq : Q≤b+d) (hs : s≤d) (hs' : s≤Q) (hc : Q*d≤s*(b+d)) :
    Fits (d+2) b R Q (Q+s) := by
  rcases hb.eq_or_lt with e|e
  · subst b;exact square hd hR hq hs hs' hc
  exact wing hd e hR hq hs hs' hc

#print axioms wing
#print axioms square_high
#print axioms square_low
#print axioms square
#print axioms cell
end RectangularH3.Middle37.Double
