import Edge739
import Band350
namespace RectangularH3.Broad331
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 90000
variable {a b c : ℕ}

theorem narrow (ha : 48≤a) (ab : a≤b) (small : b<4*a) (lo : L a b+5≤c)
    (hi : c≤L a b+41) : GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b:=by unfold L;omega
  by_cases big : 99≤a
  · exact band4 (t:=3) (by decide) big ab (by omega) (by omega) (by omega)
  rcases Tight349.consume (c:=c) (Tight349.bounded ha (by omega)) ab small (by omega) (by omega) with d|d
  · let k:=a*b/(2*L a b+41)
    refine witness (k:=k) ha ab (by omega) ?_ d
    exact (Nat.mul_le_mul_left k (show c+L a b≤2*L a b+41 by omega)).trans (Nat.div_mul_le_self _ _)
  · have hr : Tight349.rr a b c=expected a b c:= by
      unfold Tight349.rr expected
      rw [Nat.ceilDiv_eq_add_pred_div]
    rw [hr] at d
    exact anytime d
#check narrow
#print axioms narrow
end RectangularH3.Broad331
namespace RectangularH3.Broad331
set_option Elab.async false
set_option maxHeartbeats 4200000
variable {a b c : ℕ}

theorem largeGap (ha : 48≤a) (ab : a≤b) (lo : L a b≤c)
    (hi : c≤2*L a b) : 3*b<deficit a b c := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have up:=(value ha ab lo).2
  have s : expected a b c + 3*b < a*b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c+L a b)
    have h1:=Nat.mul_le_mul_left (3*b) (show c+L a b≤3*L a b by omega)
    have h2:=Nat.mul_le_mul_right (b*L a b) ha
    have h3:=Nat.mul_le_mul_right (L a b) (show 1≤b by omega)
    nlinarith only [h1,h2,h3,hi,up]
  unfold deficit
  omega

theorem ready31 (ha : 48≤a) (ab : a≤b) (lo : L a b+5≤c) (hi : c≤L a b+31) :
    2*(expected a b c/a)-b<14 ∨
      (440≤b ∧ 9*a≤b ∧ 3*(2*(expected a b c/a)-b)+32≤b) := by
  let q := expected a b c/a
  let l := L a b
  have ll : l+2=a+b := by unfold l L;omega
  change c≤l+31 at hi
  change l+5≤c at lo
  have high : expected a b c*(c+l)<c*a*b+(c+l) := (value ha ab (show L a b≤c from by exact le_trans (Nat.le_add_right _ 5) lo)).2
  have f : q*a≤expected a b c := Nat.div_mul_le_self _ _
  have upper : 48*q*(c+l)≤48*b*c+c+l := by
    apply Nat.le_of_mul_le_mul_left (c:=a) _ (by omega)
    have t := Nat.mul_le_mul_right (c+l) f
    have v := Nat.mul_le_mul_right (c+l) ha
    nlinarith only [high,t,v]
  by_cases p : 2*q-b<14
  · exact Or.inl p
  have big : 670*(c+l)≤1488*b := by
    have left:=Nat.mul_le_mul_right (c+l) (show b+14≤2*q by omega)
    have right:=Nat.mul_le_mul_left b hi
    nlinarith only [left,right,upper]
  have lower : 48*b*c+257*(c+l)≤32*b*(c+l) := by
    have t := Nat.mul_le_mul_left b (show c+54≤2*l by omega)
    have z : 257*(c+l)≤864*b := by omega
    nlinarith only [t,z]
  have concl : 48*q+256≤32*b := by
    apply Nat.le_of_mul_le_mul_right (c:=c+l) _ (by omega)
    rw [Nat.add_mul]
    omega
  change 2*q-b<14 ∨ (440≤b ∧ 9*a≤b ∧ 3*(2*q-b)+32≤b)
  omega
#check largeGap
#check ready31
#print axioms largeGap
#print axioms ready31
end RectangularH3.Broad331
