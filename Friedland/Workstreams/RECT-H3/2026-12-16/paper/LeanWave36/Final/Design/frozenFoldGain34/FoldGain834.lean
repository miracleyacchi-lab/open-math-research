import FoldGain34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem folded_gain_8 {a b c k : ℕ} (ha : a=12*k + 30) (hb : b=108*k^2 + 444*k + 451)
    (hc : c=108*k^2 + 480*k + 511) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
      ¬Certified34 a b c ∧ GridSpan a b c (expected a b c) := by
  let q := 18*k + 41
  let r := 648*k^3 + 4356*k^2 + 9626*k + 6984
  have hq : q=18*k + 41 := rfl
  have hL : L a b=108*k^2 + 456*k + 479 := by unfold L;omega
  have he : 3*(a*b)+1=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q+1 := by rw [hc];unfold r q;ring
  have upper : (a-1)*(b-1)=c+(1296*k^3 + 8352*k^2 + 17796*k + 12539) := by
    rw [show a-1=12*k + 29 by omega,show b-1=108*k^2 + 444*k + 450 by omega,hc];ring
  have tail : tailCost a b q = r+(10*k + 22) := by
    unfold tailCost
    dsimp only
    rw [show (q+1)/3=6*k + 14 by omega,show a-(6*k + 14)=6*k + 16 by omega,
      show b-(6*k + 14)=108*k^2 + 438*k + 437 by omega];unfold r;ring
  apply thin_gain (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) he hm (by omega)
  · have e : 2*(a*c)=2*r+a*L a c+(144*k^2 + 584*k + 522) := by
      rw [show L a c=108*k^2 + 492*k + 539 by unfold L;omega,ha,hc];unfold r;ring
    omega
  · have e : 2*(b*c)=2*r+b*L b c+(2592*k^3 + 13968*k^2 + 24512*k + 13994) := by
      rw [show L b c=216*k^2 + 924*k + 960 by unfold L;omega,hb,hc];unfold r;ring
    omega

#print axioms folded_gain_8
end RectangularH3.ShortPencil.Steiner.Directed.Shear
