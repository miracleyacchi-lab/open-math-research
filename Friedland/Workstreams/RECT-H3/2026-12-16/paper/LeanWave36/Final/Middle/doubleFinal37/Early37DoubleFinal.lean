import Early37DoubleCells

/-! Arbitrary height, with exact rounding on the final strip.
The proof needs no threshold on b above a, no parity or gcd gate,
and no slack assumption. -/
namespace RectangularH3.Middle37.Double
open Middle34
variable {a b c d R u n : ℕ}

theorem charges (hb : 0<b+d) (hu : u≤b+d)
    (hc : (b+d)*n+u=c) (hv : (b+2*d)*c≤R*(b+d)) :
    ∃ s, s≤d ∧ s≤u ∧ u*d≤s*(b+d) ∧ (b+d+d)*n+(u+s)≤R := by
  have h : (c+d*n)*(b+d)+u*d≤R*(b+d) := by
    calc
      _ = (b+2*d)*c := by rw [←hc];ring
      _ ≤ _ := hv
  have hw : c+d*n≤R := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) hb
  let s := min (R-(c+d*n)) (min d u)
  have h₀ : s≤R-(c+d*n) := min_le_left _ _
  have h₁ : s≤min d u := min_le_right _ _
  have h₂ : s≤d := h₁.trans (min_le_left _ _)
  have h₃ : s≤u := h₁.trans (min_le_right _ _)
  refine ⟨s,h₂,h₃,?_,?_⟩
  · have h₄ : u*d≤(R-(c+d*n))*(b+d) := by rw [Nat.sub_mul];omega
    have h₅ : u*d≤d*(b+d) := (Nat.mul_le_mul_right d hu).trans_eq (Nat.mul_comm _ _)
    have h₆ : u*d≤u*(b+d) := Nat.mul_le_mul_left _ (by omega)
    unfold s
    rcases le_total (R-(c+d*n)) (min d u) with e|e
    · rwa [min_eq_left e]
    rw [min_eq_right e]
    rcases le_total d u with x|x
    · rwa [min_eq_left x]
    rwa [min_eq_right x]
  rw [Nat.add_mul (b+d)]
  omega

theorem grid (hd : 5≤d) (hb : d+2≤b) (hR : R+2*d=(d+1)*b)
    (hv : (b+2*d)*c≤R*(b+d)) : GridSpan (d+2) b c R := by
  let n := c/(b+d)
  let u := c%(b+d)
  have he : (b+d)*n+u=c := Nat.div_add_mod _ _
  have hu : u≤b+d := (Nat.mod_lt _ (by omega : 0<b+d)).le
  obtain ⟨s,hs,hs',hc,hr⟩ := charges (by omega) hu he hv
  have F := cell hd hb hR le_rfl le_rfl (by omega) (Nat.mul_comm _ _).le
  have G := cell hd hb hR hu hs hs' hc
  rw [←he]
  exact ((F.copies n).add G).grid hr

theorem exact_layer (H : Strict a b c) (ha : 7≤a)
    (he : deficit a b c=b+2*(a-2)) : GridSpan a b c (expected a b c) := by
  obtain ⟨_,hr,hvol,_⟩ := Packet.Multi.Spare.ceiling_bounds H
  have hb := H.ordered₁
  have hsum : b+2*(a-2)+expected a b c=a*b := by
    rw [←he];unfold deficit;omega
  have hx : expected a b c+2*(a-2)=(a-2+1)*b := by
    have hp : a*b=(a-2+1)*b+b := by
      calc
        _ = (a-2+1+1)*b := by rw [show a-2+1+1=a by omega]
        _ = _ := by ring
    omega
  have hv : (b+2*(a-2))*c≤expected a b c*(b+(a-2)) := by
    have h := congrArg (·*c) hsum
    rw [Nat.add_mul] at h
    rw [show a+b+c-2=b+(a-2)+c by omega,Nat.add_mul,
      Nat.mul_comm (b+(a-2)),Nat.mul_comm c] at hvol
    omega
  have K := grid (by omega : 5≤a-2) (by omega) hx hv
  rwa [show a-2+2=a by omega] at K

#print axioms charges
#print axioms grid
#print axioms exact_layer
end RectangularH3.Middle37.Double
