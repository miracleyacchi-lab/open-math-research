import WideRibbon36
import Early35Unit

/-! A common divisor of the first-axis gap d and rate excess s can be
paid *inside* a sparse frame, shortening every ribbon by that factor.
No divisibility of q by that factor is needed. -/
namespace RectangularH3.Wide29
open Split26
variable {d e g m n q : ℕ}

theorem dilated_pure (_hg : 1≤g) (he : 1≤e) (hd : d=e*g)
    (hn : 1≤n) (m : ℕ) :
    NatRealized (d+2) (m*n) (e*n) 0 0 (e*((d+1)*n-g)) (m*(n+g)) := by
  have h₀ : g≤d := by rw [hd];exact Nat.le_mul_of_pos_left _ he
  have ht : g≤(d+1)*n := (show g≤d+1 by omega).trans (Nat.le_mul_of_pos_right _ hn)
  have J : NatRealized (d+2) n n 0 0 ((d+1)*n-g) (n+g) := by
    apply realized_bc
    apply Poles.sparse_pure (m:=g) hn (by omega)
    · rw [show (d+2)*n=(d+1)*n+n by ring]
      omega
    · exact (Nat.mul_comm _ _).le
  have H := realized_bc (pure_cross (realized_bc (pure_cross J m)) e)
  rwa [Nat.mul_comm n m,Nat.mul_comm n e,Nat.mul_comm ((d+1)*n-g) e,
    Nat.mul_comm (n+g) m] at H

theorem dilated_piece (hg : 1≤g) (he : 1≤e) (hd : d=e*g)
    (hn : 1≤n) (hr : m*n≤q)
    (hc : q+d≤(d+1)*(e*n)+m*n) :
    ∃ y : ℕ, Ribbon (d+2) q (q+m*g) (e*n) (q-m*n) y := by
  let r := q-m*n
  let T := e*((d+1)*n-g)
  let y := T-r
  have h₁ : r+m*n=q := Nat.sub_add_cancel hr
  have h₀ : g≤d := by rw [hd];exact Nat.le_mul_of_pos_left _ he
  have h₂ : T+d=(d+1)*(e*n) := by
    have hv : g≤(d+1)*n := (show g≤d+1 by omega).trans (Nat.le_mul_of_pos_right _ hn)
    calc
      _ = e*((d+1)*n-g)+e*g := by rw [←hd]
      _ = _ := by rw [←Nat.mul_add,Nat.sub_add_cancel hv];ring
  have h₃ : y+r=T := Nat.sub_add_cancel (by omega)
  have h₄ : T=((d+2)-1)*(e*n-1)+1 := by
    have hv : 1≤e*n := hn.trans (Nat.le_mul_of_pos_left _ he)
    have ht := congrArg ((d+1)*·) (Nat.sub_add_cancel hv)
    rw [Nat.mul_add,Nat.mul_one] at ht
    rw [show d+2-1=d+1 by omega];omega
  have hv : q+m*g≤q*(d+2) := by
    have hm := (Nat.le_mul_of_pos_right m hn).trans hr
    have h := Nat.mul_le_mul hm h₀
    rw [Nat.mul_add]
    omega
  refine ⟨y,⟨by omega,?_,?_⟩⟩
  · change q*y+(d+2-2+q)*r=(q*(d+2)-(q+m*g))*(e*n)
    rw [Nat.add_sub_cancel]
    apply Nat.add_right_cancel (m:=(q+m*g)*(e*n))
    calc
      _ = q*(y+r)+q*(e*n)+d*(r+m*n) := by rw [hd];ring
      _ = q*(T+d)+q*(e*n) := by rw [h₃,h₁];ring
      _ = q*(d+2)*(e*n) := by rw [h₂];ring
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel hv]
  · have G := dilated_pure hg he hd hn m
    rw [←show y+r=e*((d+1)*n-g) from h₃] at G
    have J := Middle35.marked_layer (by omega : 1≤d+2) (h₃.trans h₄) G
    rw [h₁,show m*(n+g)=q+m*g-r by rw [Nat.mul_add];omega] at J
    exact J

#print axioms dilated_pure
#print axioms dilated_piece
end RectangularH3.Wide29
