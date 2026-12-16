import WideRibbon36
import Early35Unit

/-! An exact marked ribbon for arbitrary denominator q and excess s.
The s*n by d*n complementary rectangle is built from the transpose
of a single-pole square by honest axis splits. -/
namespace RectangularH3.Wide29
open Split26
variable {a d n q s : ℕ}

theorem ribbon_pure (hd : 1≤d) (hn : 1≤n) (s : ℕ) :
    NatRealized (d+2) (s*n) (d*n) 0 0 (d*((d+1)*n-1)) (s*(n+1)) := by
  have hn' : 1≤(d+1)*n := by
    have := Nat.le_mul_of_pos_left n (show 0<d+1 by omega)
    omega
  have J : NatRealized (d+2) n n 0 0 ((d+1)*n-1) (n+1) := by
    apply realized_bc
    apply Poles.sparse_pure (m:=1) hn (by omega)
    · rw [show d+2=(d+1)+1 by omega,Nat.add_mul (d+1) 1 n,Nat.one_mul]
      omega
    · exact (Nat.mul_comm _ _).le
  have H := realized_bc (pure_cross (realized_bc (pure_cross J s)) d)
  rwa [Nat.mul_comm n s,Nat.mul_comm n d,Nat.mul_comm ((d+1)*n-1) d,
    Nat.mul_comm (n+1) s] at H

theorem ribbon_piece (hd : 1≤d) (hn : 1≤n)
    (hr : s*n≤q) (hc : q+d≤(d+1)*(d*n)+s*n) :
    ∃ y : ℕ, Ribbon (d+2) q (q+s) (d*n) (q-s*n) y := by
  let r := q-s*n
  let T := d*((d+1)*n-1)
  let y := T-r
  have h₁ : r+s*n=q := Nat.sub_add_cancel hr
  have h₂ : T+d=(d+1)*(d*n) := by
    have hv : 1≤(d+1)*n :=
      hn.trans (Nat.le_mul_of_pos_left n (by omega))
    unfold T
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hv];ring
  have h₃ : y+r=T := Nat.sub_add_cancel (by omega)
  have h₄ : T=((d+2)-1)*(d*n-1)+1 := by
    have hv : 1≤d*n := hn.trans (Nat.le_mul_of_pos_left n hd)
    have ht := congrArg ((d+1)*·) (Nat.sub_add_cancel hv)
    rw [Nat.mul_add,Nat.mul_one] at ht
    rw [show d+2-1=d+1 by omega];omega
  have hv : q+s≤q*(d+2) := by
    have hs := (Nat.le_mul_of_pos_right s hn).trans hr
    have h := Nat.mul_le_mul_left q (show 2≤d+2 by omega)
    omega
  refine ⟨y,⟨by omega,?_,?_⟩⟩
  · change q*y+(d+2-2+q)*r=(q*(d+2)-(q+s))*(d*n)
    rw [Nat.add_sub_cancel]
    apply Nat.add_right_cancel (m:=(q+s)*(d*n))
    calc
      _ = q*(y+r)+q*(d*n)+d*(r+s*n) := by ring
      _ = q*(T+d)+q*(d*n) := by rw [h₃,h₁];ring
      _ = q*(d+2)*(d*n) := by rw [h₂];ring
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel hv]
  · have g := ribbon_pure hd hn s
    rw [←show y+r=d*((d+1)*n-1) from h₃] at g
    have G := Middle35.marked_layer (by omega : 1≤d+2) (h₃.trans h₄) g
    rw [h₁,show s*(n+1)=q+s-r by rw [Nat.mul_succ];omega] at G
    exact G

#print axioms ribbon_pure
#print axioms ribbon_piece
end RectangularH3.Wide29
