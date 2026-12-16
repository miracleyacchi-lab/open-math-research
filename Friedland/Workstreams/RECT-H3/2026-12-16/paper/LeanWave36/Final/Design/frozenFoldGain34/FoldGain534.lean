import FoldGain34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem folded_gain_5 {a b c k : ℕ} (ha : a=12*k + 33) (hb : b=108*k^2 + 534*k + 658)
    (hc : c=108*k^2 + 552*k + 697) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
      ¬Certified34 a b c ∧ GridSpan a b c (expected a b c) := by
  let q := 18*k + 47
  let r := 648*k^3 + 5004*k^2 + 12830*k + 10920
  have hq : q=18*k + 47 := rfl
  have hL : L a b=108*k^2 + 546*k + 689 := by unfold L;omega
  have he : 3*(a*b)+1=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q+1 := by rw [hc];unfold r q;ring
  have upper : (a-1)*(b-1)=c+(1296*k^3 + 9756*k^2 + 24420*k + 20327) := by
    rw [show a-1=12*k + 32 by omega,show b-1=108*k^2 + 534*k + 657 by omega,hc];ring
  have tail : tailCost a b q = r+(4*k + 10) := by
    unfold tailCost
    dsimp only
    rw [show (q+1)/3=6*k + 16 by omega,show a-(6*k + 16)=6*k + 17 by omega,
      show b-(6*k + 16)=108*k^2 + 528*k + 642 by omega];unfold r;ring
  apply thin_gain (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) he hm (by omega)
  · have e : 2*(a*c)=2*r+a*L a c+(36*k^2 + 152*k + 138) := by
      rw [show L a c=108*k^2 + 564*k + 728 by unfold L;omega,ha,hc];unfold r;ring
    omega
  · have e : 2*(b*c)=2*r+b*L b c+(648*k^3 + 4032*k^2 + 8078*k + 5138) := by
      rw [show L b c=216*k^2 + 1086*k + 1353 by unfold L;omega,hb,hc];unfold r;ring
    omega

#print axioms folded_gain_5
end RectangularH3.ShortPencil.Steiner.Directed.Shear
