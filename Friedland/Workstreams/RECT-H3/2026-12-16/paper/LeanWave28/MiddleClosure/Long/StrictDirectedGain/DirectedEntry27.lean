import DirectedLocal27
import SteinerUnpadded27

namespace RectangularH3.ShortPencil.Steiner.Directed
open MvPolynomial

theorem two_three_even {a b u v t n r : ℕ} (hab : a≤b)
    (ht : 3≤t) (ha : t≤a) (h₃ : size n≤a)
    (hmark : u*t+v*size n≤r) (hpair : 2*(a*b)≤2*r+t*L a b)
    (htriple : 3*(a*b)≤3*r+size n*L a b) :
    GridSpan a b (2*u+3*v) r := by
  classical
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local ht ha hab hpair
  let : Fintype P := fp
  have hm : u*Fintype.card P+v*Fintype.card (Fin (size n))≤r := by
    rwa [hP,Fintype.card_fin]
  have h := Hetero.join_mix hm mark (moment (t:=size n)) hF
    (even_local h₃ (h₃.trans hab) htriple)
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using h

/-- A head of even order 6n+4 has no underlying unoriented Steiner
triple system. The directed face construction still has the exact
local budget, and only two pair corrections are needed globally. -/
theorem even_grid {a b c n r : ℕ} (hab : a≤b) (hc : c≠1) (ha : size n≤a)
    (hcost : 3*(a*b)≤3*r+size n*L a b)
    (hmark : c*size n≤3*r) : GridSpan a b c r := by
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  let p := 4*n+3
  have hp : 3*p=2*size n+1 := by unfold p size; omega
  have hu : u≤2 := by unfold u minPairPlanes; split <;> omega
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  have hbudget : 3*(u*p+v*size n)≤3*r+2 := by
    calc
      _ = u*(3*p)+3*v*size n := by ring
      _ = c*size n+u := by rw [hp,hcv]; ring
      _ ≤ 3*r+2 := Nat.add_le_add hmark hu
  have hpair : 2*(a*b)≤2*r+p*L a b := by
    have h := Nat.mul_le_mul_right (L a b) (show 2*size n≤3*p by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at h
    omega
  rw [hcv]
  exact two_three_even hab (by unfold p; omega) (show p≤a by omega) ha (by omega) hpair hcost

theorem even_aligned {a b c n : ℕ} (hab : a≤b)
    (hc : c≠1) (ha : size n≤a) (he : 3*(a*b)=size n*(L a b+c)) :
    GridSpan a b c (expected a b c) := by
  have h := (expected_between_thirds (by unfold size at ha; omega : 2<a+b) he).1
  apply even_grid hab hc ha _ h
  rw [Nat.mul_add,Nat.mul_comm (size n) c] at he
  omega

/-- Full unpadded theorem for every positive q=1 mod 3 from order four.
The even case alternates directed K4, the odd case uses Skolem. -/
theorem one_mod_three_grid {a b c q r : ℕ} (hab : a≤b) (hc : c≠1)
    (hq : q%3=1) (h0 : 4≤q) (ha : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hmark : c*q≤3*r) : GridSpan a b c r := by
  by_cases h : q%6=1
  · exact unpadded_head_grid hab hc (show AdmissibleHead q from ⟨by omega,.inl h⟩)
      (by omega) ha hcost hmark
  · have he : q=size (q/6) := by unfold size; omega
    rw [he] at ha hcost hmark
    exact even_grid hab hc ha hcost hmark

#print axioms two_three_even
#print axioms one_mod_three_grid
#print axioms even_aligned
end RectangularH3.ShortPencil.Steiner.Directed
