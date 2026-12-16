import ShearRoundedSharp34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- The new four-plane route is necessary relative to all three
orientations of Certified33; its gain is unbounded, not just a test case. -/
theorem sharp_gain {a b c k : ℕ} (ha : a=6*k+21) (hb : b=30*k+115)
    (hc : c=54*k+181) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    ¬Certified33 a b c ∧ expected a b c<tailCost a b (6*k+23) ∧
    GridSpan a b c (expected a b c) := by
  let q := 6*k+23
  let r := 108*k^2+776*k+1388
  let D := a+b+c-2
  have hL : L a b=36*k+134 := by unfold L;omega
  have hD : D=90*k+315 := by unfold D;omega
  have hq : q=6*k+23 := rfl
  have he : 3*(a*b)+1=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q+1 := by rw [hc];unfold r q;ring
  have ht : 3*(D*r)=3*(a*b*c)+D := by rw [hD,ha,hb,hc];unfold r;ring
  have hr : expected a b c=r := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul (show 0<D by omega)).mpr (by omega)
    have hu : a*b*c≤D*expected a b c := (ceilDiv_le_iff_le_mul (by omega : 0<D)).mp le_rfl
    change r≤expected a b c
    by_contra e
    have hz := Nat.mul_le_mul_left D (show expected a b c+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one] at hz
    omega
  have upper : (a-1)*(b-1)=c+180*k^2+1230*k+2099 := by
    rw [show a-1=6*k+20 by omega,show b-1=30*k+114 by omega,hc];ring
  have tail : tailCost a b q = r+4*k^2+18*k+11 := by
    unfold tailCost
    dsimp only
    rw [show (q+1)/3=2*k+8 by omega,show a-(2*k+8)=4*k+13 by omega,
      show b-(2*k+8)=28*k+107 by omega];unfold r;ring
  have hbad : ¬Ready29 a b c q r := by
    have em := congrArg (fun x : ℕ => x*L a b) (show 3*(2*q/3)+1=2*q by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_assoc 2 q] at em
    unfold Ready29
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,
    fails33_sharp hr.symm (by omega) (by omega) (by omega) (by omega) he hm hbad ?_ ?_,
    by rw [hr];change r<tailCost a b q;omega,?_⟩
  · have e : 2*(a*c)=2*r+a*L a c+72*k^2+428*k+626 := by
      rw [show L a c=60*k+200 by unfold L;omega,ha,hc];unfold r;ring
    omega
  · have e : 2*(b*c)=2*r+b*L b c+504*k^2+3248*k+5044 := by
      rw [show L b c=84*k+294 by unfold L;omega,hb,hc];unfold r;ring
    omega
  rw [hr]
  apply sharp_grid (q:=q) (by omega) (by omega) (by omega) hr.symm
    (by omega) (by omega) (by omega) (by omega) _ (.inr (.inl ⟨by omega,by omega⟩))
  apply price_enough (a:=a) (b:=b) (by omega) (by omega) (by omega) _
    (.inl (by omega))
  rw [show 2*a-q+2*(q-a)=q by omega]
  omega

#print axioms sharp_gain
end RectangularH3.ShortPencil.Steiner.Directed.Shear
