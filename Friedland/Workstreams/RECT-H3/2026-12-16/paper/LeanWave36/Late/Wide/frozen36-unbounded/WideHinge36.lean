import WideSingle36
import WideTiling36
import WideHeight34

/-! Interlock s+1 exact marked ribbons and lift their first dimension.
Neither the numerator nor denominator is bounded by an absolute constant. -/
namespace RectangularH3.Wide29
open Split26
variable {a d q s n m t : ℕ}

theorem ribbon_hinge (hd : 2≤d) (hs : 1≤s) (hq : s+2≤q) (hsq : s*s≤q) :
    ∃ y : ℕ, (q*(d+2)-(q+s))*(d*(q-1))=(q+s)*(d+2-2)+q*(q+s+y) ∧
      NatRealized (d+2) q (d*(q-1)) (q+s) 0 y 0 := by
  obtain ⟨n,m,t,hn,hm,ht,hu,h⟩ := ribbon_tile hs hq hsq
  have hr : s*n≤q := by rw [Nat.mul_succ] at hu;omega
  have hc := ribbon_room hd hn h
  have hc' : q≤s*(n+1)+2*(n+1)+2 := by rw [Nat.mul_succ];omega
  obtain ⟨y,g⟩ := ribbon_piece (by omega : 1≤d) hn hr hc
  obtain ⟨z,f⟩ := ribbon_piece (by omega : 1≤d) (by omega : 1≤n+1) hu
    (ribbon_room hd (by omega) hc')
  have hj := ribbon_tally hs hq hm ht hu
  have G := (g.times m (by omega)).add (f.times t (by omega)) hj.le
  have hw : m*(d*n)+t*(d*(n+1))=d*(q-1) := by rw [←ht];ring
  rw [hj,hw] at G
  exact ⟨_,G.finish⟩

theorem ribbon_lift_of (hd : 2≤d) (hs : 1≤s) (hq : s+2≤q) (seed :
    ∃ y : ℕ, (q*(d+2)-(q+s))*(d*(q-1))=(q+s)*(d+2-2)+q*(q+s+y) ∧
      NatRealized (d+2) q (d*(q-1)) (q+s) 0 y 0)
    (j : ℕ) :
    ∃ y : ℕ, (q*(d+2+q*j)-(q+s))*(d*(q-1))=
      (q+s)*(d+2+q*j-2)+q*(q+s+y) ∧
      NatRealized (d+2+q*j) q (d*(q-1)) (q+s) 0 y 0 := by
  obtain ⟨y,h,g⟩ := seed
  let w := d*(q-1)
  have hw : q≤w := by
    have := Nat.mul_le_mul_right (q-1) hd
    unfold w;omega
  have hp : q+s≤q*(d+2) := by
    have := Nat.mul_le_mul_left q (show 2≤d+2 by omega)
    omega
  let D := w*q-(q+s)
  have H : 3*q≤w*q := Nat.mul_le_mul_right q (by omega)
  have he : D+(q+s)=w*q := Nat.sub_add_cancel (by omega)
  have he' : q≤D := by unfold D;omega
  have G := raise_height (by omega) hw (by omega) he he' g j
  have F := lifted_cost (by omega) hp he h j
  exact ⟨_,F,G⟩

theorem ribbon_lift (hd : 2≤d) (hs : 1≤s) (hq : s+2≤q) (hsq : s*s≤q)
    (j : ℕ) :
    ∃ y : ℕ, (q*(d+2+q*j)-(q+s))*(d*(q-1))=
      (q+s)*(d+2+q*j-2)+q*(q+s+y) ∧
      NatRealized (d+2+q*j) q (d*(q-1)) (q+s) 0 y 0 :=
  ribbon_lift_of hd hs hq (ribbon_hinge hd hs hq hsq) j

theorem ribbon_anchor (ha : 4≤a) (hs : 1≤s) (hq : s+2≤q) (hsq : s*s≤q) :
    ∃ y : ℕ, (q*a-(q+s))*((2+(a-4)%q)*(q-1))=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q ((2+(a-4)%q)*(q-1)) (q+s) 0 y 0 := by
  have H := ribbon_lift (by omega : 2≤2+(a-4)%q) hs hq hsq ((a-4)/q)
  have h₀ := Nat.mod_add_div (a-4) q
  rwa [show 2+(a-4)%q+2+q*((a-4)/q)=a by omega] at H

#print axioms ribbon_hinge
#print axioms ribbon_lift_of
#print axioms ribbon_lift
#print axioms ribbon_anchor
end RectangularH3.Wide29
