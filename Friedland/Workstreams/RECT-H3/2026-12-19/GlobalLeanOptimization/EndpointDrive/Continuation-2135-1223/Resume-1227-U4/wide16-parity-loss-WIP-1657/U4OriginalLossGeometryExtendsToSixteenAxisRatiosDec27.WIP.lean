import U4OriginalNearSquareSmall150ExactLossesDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2600000

lemma sliceSizesWide16 {a b c r : ℕ} (s : Strict a b c) (ha : 100000≤a)
    (thin : b≤16*a) (cc : c≤2*L a b) (hr : expected a b c=r) :
    a/6≤r/c ∧ 33*(r/c)≤16*a+7 := by
  let l := L a b
  let W := l+c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have len : l+2=a+b := by unfold l L;omega
  change c≤2*l at cc
  have wp : 0<W := by unfold W;omega
  have cp : 0<c := by omega
  have low : W≤6*b := by unfold W;omega
  have high : a+2*b≤W+1 := by unfold W;omega
  obtain ⟨x,y⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  rw [hr] at x y
  change a*b*c ≤ r*W at x
  change r*W<a*b*c+W at y
  have uw : 33*(a*b) ≤ (16*a+6)*W := by
    nlinarith only [Nat.mul_le_mul_left (16*a) high,Nat.mul_le_mul_left a thin,show 16*a≤6*W by omega]
  have v : 6*(a/6*W) ≤ 6*(a*b) := by
    nlinarith only [Nat.mul_le_mul_right W (show 6*(a/6)≤a by omega),Nat.mul_le_mul_left a low]
  constructor
  · rw [Nat.le_div_iff_mul_le cp]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [x,Nat.mul_le_mul_right c v]
  apply Nat.le_of_mul_le_mul_right _ cp
  apply Nat.le_of_mul_le_mul_right _ wp
  nlinarith only [y,Nat.mul_le_mul_right c uw,Nat.mul_le_mul_right W (show 33≤c by omega),
    Nat.mul_le_mul_right W (Nat.div_mul_le_self r c)]

theorem lowerAxisWide16 {a b c : ℕ} (s : Strict a b c) (ha : 100000≤a) (thin : b≤16*a) (cc : c≤2*L a b)
    (vol : let r := expected a b c
           c*deficit a b c+losses (L a b) (deficit a b c) (r/c) c (r%c)≤r*L a b) :
    ∃ d p, Slice a b c (expected a b c) d p := by
  let r := expected a b c
  let n := r/c
  let p := a/40-3
  let l := L a b
  let E := deficit a b c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have er : E+r=a*b := Nat.sub_add_cancel (strict_rank_range0143 s).2.le
  have len : l+2=a+b := by unfold l L;omega
  obtain ⟨pn,np⟩ := sliceSizesWide16 s ha thin cc (show expected a b c=r from rfl)
  have pn' : p≤n := by unfold p n;omega
  change 33*n≤16*a+7 at np
  have h : c*E+losses l E n c (r%c)≤(n*c+r%c)*l := by
    rw [show n*c+r%c=r by unfold n;rw [Nat.mul_comm,Nat.div_add_mod]]
    exact vol
  obtain ⟨d,dp,dl,lo,hi⟩ := chooseD (by omega) (Nat.mod_lt r (by omega)) h
  have big := Nat.mul_le_mul_left p (show 2000≤p-1 by unfold p;omega)
  have pay : 2*(d+n-1)≤2000*p := by unfold p;omega
  have pw : 2*(d+n-1)≤p*(p-1) := pay.trans big
  refine ⟨d,p,by omega,ab,by change 1≤n;unfold p at *;omega,dp,pn',by change 2*(n+1)+p≤a;unfold p at *;omega,pw,?_,?_⟩
  · change a*b≤r+l*n+2*(d*(r%c)/c)
    omega
  · change a*b+2*d≤r+l*(n+1)+2*(d*(r%c)/c)
    omega
#check @sliceSizesWide16
#print axioms sliceSizesWide16
#check @lowerAxisWide16
#print axioms lowerAxisWide16


end RectangularH3.V24Central
