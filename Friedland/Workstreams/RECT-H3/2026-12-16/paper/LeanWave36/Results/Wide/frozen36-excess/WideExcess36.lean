import WideResidue36
import WideCores34

/-! A single exact block with s extra owners, followed by a stable
pure tail at the target width itself. No q≤a restriction. -/
namespace RectangularH3.Wide29
open Split26
variable {a q s w y b n : ℕ}

theorem excess_grid (hq : 0<q) (ha : s+2≤a) (hw : w≤b)
    (he : (q*a-(q+s))*w=(q+s)*(a-2)+q*(q+s+y))
    (g : NatRealized a q w (q+s) 0 y 0)
    (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*((q+s)*n)) :
    GridSpan a (q*n) b ((q+s)*n) := by
  let D := q*a-(q+s)
  let R := (q+s)*n
  have hp : q+s≤q*a := by
    have h₁ := Nat.mul_le_mul_left q ha
    have h₂ : s≤q*s := Nat.le_mul_of_pos_left _ hq
    rw [Nat.mul_add] at h₁
    omega
  have hd : D+(q+s)=a*q := by rw [Nat.mul_comm a q];exact Nat.sub_add_cancel hp
  have h₀ := (Nat.mul_le_mul_left (q*a-(q+s)) hw).trans hc
  rw [he] at h₀
  have hy : q+s+y≤R :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h₀) hq
  have h₁ : D*(b-w)≤q*(R-(q+s+y)) := by
    unfold D R
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have f := Poles.excess_band hq ha hd h₁
  have H := realized_nat_split a q w (b-w) (q+s) 0 0 0 y (R-(q+s+y)) 0 g
    (by rw [Nat.zero_add];exact f)
  rw [Nat.add_sub_of_le hw,show y+(R-(q+s+y))=R-(q+s) by omega] at H
  have G : Block a b q (q+s) R 1 := by
    unfold Block
    rw [Nat.mul_one,Nat.mul_one]
    exact H
  have K := block_repeat G n (by rw [Nat.one_mul])
  unfold Block at K
  rw [Nat.one_mul,show R-(q+s)*n=0 from Nat.sub_self _] at K
  exact grid_of_realized K

#print axioms excess_grid
end RectangularH3.Wide29
