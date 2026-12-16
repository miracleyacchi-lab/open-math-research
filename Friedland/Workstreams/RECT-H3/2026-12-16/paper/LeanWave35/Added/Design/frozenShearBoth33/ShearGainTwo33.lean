import ShearCompletePrice33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- A perfect long format whose triple owner quota exceeds a by 2 and
cannot be rounded down even by a single label. -/
theorem gain2_core33 {a b c k : ℕ} (ha : a=6*k+9) (hb : b=24*k+44) (hc : c=42*k+57) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    3*(a*b)=3*expected a b c+(6*k+11)*L a b ∧ 3*expected a b c=c*(6*k+11) ∧
    ¬Certified32 a b c := by
  let q := 6*k+11
  let r := (14*k+19)*q
  have hL : L a b=30*k+51 := by unfold L;omega
  have he : 3*(a*b)=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q := by rw [hc];unfold r;ring
  have heq : a*b*c=(a+b+c-2)*r := by
    rw [show a+b+c-2=72*k+108 by omega,ha,hb,hc];unfold r q;ring
  have hd : 0<a+b+c-2 := by omega
  have hr : expected a b c=r := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).mpr heq.le
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [←heq]
      exact (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have hu : (a-1)*(b-1)=c+144*k^2+408*k+287 := by
    rw [show a-1=6*k+8 by omega,show b-1=24*k+43 by omega,hc];ring
  refine ⟨by omega,by omega,by omega,by omega,by omega,by rwa [hr],by rwa [hr],
    fails32 hr.symm (by omega) (by omega) (by unfold q;omega : a<q) (by unfold q;omega) he hm ?_ ?_⟩
  · have e : 2*(a*c)=2*r+a*L a c+48*k^2+88*k+32 := by
      rw [show L a c=48*k+64 by unfold L;omega,ha,hc];unfold r q;ring
    omega
  · have e : 2*(b*c)=2*r+b*L b c+264*k^2+616*k+242 := by
      rw [show L b c=66*k+99 by unfold L;omega,hb,hc];unfold r q;ring
    omega

#print axioms gain2_core33
end RectangularH3.ShortPencil.Steiner.Directed.Shear


namespace RectangularH3.ShortPencil.Steiner.Directed

theorem long_gain2_33 {a b c k : ℕ} (ha : a=6*k+9) (hb : b=24*k+44) (hc : c=42*k+57) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧ ¬Certified32 a b c ∧
    Certified33 a b c ∧ GridSpan a b c (expected a b c) := by
  obtain ⟨hA,hab,hbc,hu,hL,he,hm,hfail⟩ := Shear.gain2_core33 ha hb hc
  exact ⟨hA,hab,hbc,hu,hL,hfail,long_regular33 hA hab hL rfl (by omega : 3≤6*k+11)
    he.le hm.ge (.inr (.inl (by omega))) (.inl (by omega))⟩

#print axioms long_gain2_33
end RectangularH3.ShortPencil.Steiner.Directed
