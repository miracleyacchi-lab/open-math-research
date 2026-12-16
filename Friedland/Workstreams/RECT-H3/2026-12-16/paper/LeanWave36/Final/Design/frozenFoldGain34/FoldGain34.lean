import FoldComplete34
import ShearRoundedSharp34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem thin_gain {a b c q r : ℕ} (ha : 6≤a) (hab : a≤b) (hc : L a b<c)
    (hu : c<(a-1)*(b-1)) (hodd : c%2=1) (hc3 : c%3=1)
    (hq : a<q) (hq3 : q%3=2) (hz : 3*a=2*q+5 ∨ 3*a=2*q+8)
    (he : 3*(a*b)+1=3*r+q*L a b) (hm : 3*r=c*q+1)
    (hlo : r<tailCost a b q)
    (H' : 2*r+a*L a c<2*(a*c)) (H'' : 2*r+b*L b c<2*(b*c)) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
      ¬Certified34 a b c ∧ GridSpan a b c (expected a b c) := by
  have hL : 1<L a b := by unfold L;omega
  let D := a+b+c-2
  have hD : D=L a b+c := by unfold D L;omega
  have ht : 3*(D*r)=3*(a*b*c)+D := by
    calc
      _ = (3*r)*L a b+3*r*c := by rw [hD];ring
      _ = (c*q+1)*L a b+3*r*c := by rw [hm]
      _ = (3*r+q*L a b)*c+L a b := by ring
      _ = _ := by rw [←he,hD];ring
  have hr : expected a b c=r := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul (show 0<D by omega)).mpr (by omega)
    have h : a*b*c≤D*expected a b c := (ceilDiv_le_iff_le_mul (by omega : 0<D)).mp le_rfl
    change r≤expected a b c
    by_contra e
    have hb := Nat.mul_le_mul_left D (show expected a b c+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one] at hb
    omega
  have hbad : ¬Ready29 a b c q r := by
    have em := congrArg (fun x : ℕ => x*L a b) (show 3*(2*q/3)+1=2*q by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_assoc 2 q] at em
    have h3 : 3≤L a b := by unfold L;omega
    unfold Ready29
    omega
  refine ⟨ha,hab,by unfold L at hc;omega,hu,hc,?_,
    long_quota34 ha hab hc hr.symm (by omega : 3≤q) (by omega) (by omega)⟩
  rintro (h|h)
  · exact fails33_sharp hr.symm hodd hL hq (by omega) he hm hbad H' H'' h
  obtain ⟨_,_,_,p,_,hco,hM,hF⟩ := (wide34_iff hr.symm).mp h
  have eq : p=q := by
    by_cases h1 : q≤p
    · by_contra hne
      have hh := Nat.mul_le_mul_left c (show q+1≤p by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have hh := Nat.mul_le_mul_right (L a b) (show p+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  subst p
  unfold Fits at hF
  rcases hF with h|h|⟨_,h|h|h⟩
  · omega
  · omega
  · exact hbad h
  · omega
  · omega

#print axioms thin_gain
end RectangularH3.ShortPencil.Steiner.Directed.Shear
