import ShearPrice32
import ShearGain32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- The separation survives the earlier Steiner, optimized mixed and
both wide selectors, even when they may run at any later point of the
same critical plateau. These are exactly the base tests inside Plain32. -/
theorem full_gain {a b c k : ℕ} (ha : a=6*k+5) (hb : b=16*k+16) (hc : c=26*k+21) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    (∀ t, c≤t → expected a b c=expected a b t →
      ¬AllSteinerCertified a b t ∧ ¬MixedOptimalCertified a b t ∧
      ¬Certified31 a b t ∧ ¬Wide.Certified a b t ∧ ¬Wide.OddCertified a b t) ∧
    Certified32 a b c ∧ GridSpan a b c (expected a b c) := by
  obtain ⟨hA,hab,hbc,hu,hL,he,hr,hfail⟩ := perfect_core ha hb hc
  have hg := long_gain32 ha hb hc
  refine ⟨hA,hab,hbc,hu,hL,?_,hg.2.2.2.2.2.2⟩
  have hl : L a b=22*k+19 := by unfold L;omega
  have h0 : 0<L a b := by omega
  intro t ht hf
  have et := perfect_plateau (by omega : 0<2*k+2) h0 he hr ht hf
  subst t
  let r := expected a b c
  have ho : ¬Wide.OddGate a b c r := by
    apply no_odd_exact (by omega : 2≤2*k+2) h0 _ hr
    rw [he,hr];ring
  have co : 3*r+a*L a b<3*(a*b) := by
    have e : 3*(a*b)=3*r+a*L a b+22*k+19 := by
      unfold r
      rw [hr,hl,ha,hb,hc];ring
    omega
  have ca : 2*r+a*L a c<2*(a*c) := by
    have e : 2*(a*c)=2*r+a*L a c+16*k^2+20*k+6 := by
      unfold r
      rw [hr,show L a c=32*k+24 by unfold L;omega,ha,hc];ring
    omega
  have cb : 2*r+b*L b c<2*(b*c) := by
    have e : 2*(b*c)=2*r+b*L b c+56*k^2+84*k+28 := by
      unfold r
      rw [hr,show L b c=42*k+35 by unfold L;omega,hb,hc];ring
    omega
  have go := no_old_three (c:=c) co
  have ga := no_old_three (c:=b) (by omega : 3*r+a*L a c<3*(a*c))
  have gb := no_old_three (c:=a) (by omega : 3*r+b*L b c<3*(b*c))
  have pa := no_old_two (c:=b) ca
  have pb := no_old_two (c:=a) cb
  refine ⟨?_,?_,hfail,?_,?_⟩
  · rintro (h|h|h)
    · exact go.1 h
    · exact ga.1 h
    · exact gb.1 h
  · rintro (h|h|h)
    · exact go.2 h
    · exact ga.2 h
    · exact gb.2 h
  · rintro (h|h|h)
    · obtain ⟨_,_,h,_⟩ := h;omega
    · exact pa.1 h
    · exact pb.1 h
  · rintro (h|h|h)
    · exact ho h
    · exact pa.2 h
    · exact pb.2 h

#print axioms full_gain
end RectangularH3.ShortPencil.Steiner.Directed.Shear
