import Early36Hinge
import WideRibbon36
import WideSparse33

/-! The integer-height owner construction. The pure chart in each
part is paid by the exact arms both from this part and other parts.
In contrast with a density-one ribbon, its slope j is arbitrary. -/
namespace RectangularH3.Middle36
open Split26 Wide29
variable {j d s n q l w : ℕ}

theorem pure_square (hj : 2≤j) (hn : 0<n) :
    NatRealized (2*j) n n 0 0 (j*n-1) (j*n+1) := by
  have h : NatRealized 3 n n 0 0 (n+1) (2*n-1) :=
    Poles.sparse_pure hn (by decide : 1+2≤3) (by omega)
      (by rw [Nat.mul_comm])
  have g := pure_pad (realized_bc h) (j-2) (j-1)
  rw [show 3+(j-2)+(j-1)=2*j by omega,Nat.mul_sub,Nat.mul_sub,
    Nat.mul_comm n j,Nat.mul_comm n 2,Nat.mul_one] at g
  have := Nat.mul_le_mul_right n hj
  rwa [show 2*n-1+(j*n-2*n)=j*n-1 by omega,
    show n+1+(j*n-n)=j*n+1 by omega] at g

theorem part_cost (hj : 2≤j) (hl : l+s*n=q) (hw : n*(j*d)=w)
    (hp : s≤q) (hy : d+l≤w) :
    q*(j*(w-(d+l)))+(d+q)*(j*l)=(q*(2*j)-(j*q+s))*w := by
  have hq : j*q+s≤q*(2*j) := by
    have := Nat.mul_le_mul_right q hj
    rw [show q*(2*j)=2*(j*q) by ring];omega
  apply Nat.add_right_cancel (m:=(j*q+s)*w)
  rw [←Nat.add_mul,Nat.sub_add_cancel hq]
  have hu : j*(w-(d+l))+j*(d+l)=j*w := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hy]
  have he : s*w+d*(j*l)=q*(j*d) := by rw [←hw,←hl];ring
  calc
    _ = q*(j*(w-(d+l)))+q*(j*l)+(s*w+d*(j*l))+j*q*w := by ring
    _ = q*(j*(w-(d+l)))+q*(j*l)+q*(j*d)+j*q*w := by rw [he]
    _ = q*(j*(w-(d+l))+j*(d+l))+j*q*w := by ring
    _ = _ := by rw [hu];ring

theorem part (hj : 2≤j) (hd : d=2*j-2) (hn : 0<n)
    (hl : l+s*n=q) (hl' : l≠1) (hw : n*(j*d)=w)
    (hw' : 2*j+1≤w) (hy : d+l≤w) :
    Ribbon (2*j) q (j*q+s) w (j*l) (j*(w-(d+l))) := by
  have hq : s≤q := by have := Nat.le_mul_of_pos_right s hn;omega
  have h₁ : j*l+j*(s*n)=j*q := by rw [←Nat.mul_add,hl]
  refine ⟨by omega,?_,?_⟩
  · rw [←hd];exact part_cost hj hl hw hq hy
  have h₂ : j*(w-(d+l))+j*l=j*(w-d) := by rw [←Nat.mul_add];congr 1;omega
  have h₃ : j*w=j*(2*j-2)+(j*(w-(d+l))+j*l) := by
    rw [h₂,←hd,←Nat.mul_add,Nat.add_sub_of_le (by omega : d≤w)]
  have g := pure_cross (pure_blocks (pure_square hj hn) (j*d)) s
  have hg : (j*n-1)*(j*d)=j*(w-d) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,←hw,show j*n*(j*d)=j*(n*(j*d)) by ring]
  have hz : (j*n+1)*s=j*q+s-j*l := by
    rw [show (j*n+1)*s=j*(s*n)+s by ring];omega
  rw [Nat.mul_comm n s,hw,hg,hz,←h₂] at g
  have h := mark_height hj hw' h₃ hl' g
  rwa [hl] at h

#print axioms pure_square
#print axioms part_cost
#print axioms part
end RectangularH3.Middle36
