import ShearCompletePrice33
import ShearPrice32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- At a perfectly aligned format the new quota fixes c as the end
of the plateau, without requiring 3 to divide the quota. -/
theorem aligned_plateau {a b c t q : ℕ} (hq : 0<q) (h0 : 0<L a b)
    (he : 3*(a*b)=3*expected a b c+q*L a b) (hr : 3*expected a b c=c*q)
    (ht : c≤t) (hf : expected a b c=expected a b t) : t=c := by
  have hx : a+b+t-2=L a b+t := by unfold L at *;omega
  have hm : a*b*t≤(L a b+t)*expected a b c := by
    rw [hf,←hx]
    exact (ceilDiv_le_iff_le_mul (show 0<a+b+t-2 by omega)).mp le_rfl
  have hy : q*L a b*t+q*c*t≤q*L a b*c+q*c*t := by
    calc
      _ = 3*(a*b)*t := by rw [he,hr];ring
      _ = 3*(a*b*t) := by ring
      _ ≤ 3*((L a b+t)*expected a b c) := Nat.mul_le_mul_left _ hm
      _ = (L a b+t)*(3*expected a b c) := by ring
      _ = _ := by rw [hr];ring
  exact le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hy)
    (Nat.mul_pos hq h0)) ht

theorem no_odd_nonthird {a b c r q : ℕ} (hq : q%3≠0) (h0 : 0<L a b)
    (hc : 2*q+1<c) (he : 3*(a*b)=3*r+q*L a b) (hr : 3*r=c*q) :
    ¬Wide.OddGate a b c r := by
  rintro ⟨ho,h⟩
  obtain ⟨_,_,t,s,_,_,_,ht,hm,_⟩ := Wide.odd_budget_optimal.mp h
  have lower : 2*q≤3*t := by
    apply Nat.le_of_mul_le_mul_right _ h0
    rw [Nat.mul_assoc,Nat.mul_assoc 3];omega
  have m := Nat.mul_le_mul_left (c/2) (show 2*q+1≤3*t by omega)
  have e : c/2*(2*q+1)+q=c*q+c/2 := by
    calc
      _ = (2*(c/2)+1)*q+c/2 := by ring
      _ = _ := by rw [show 2*(c/2)+1=c by omega]
  rw [Nat.mul_left_comm (c/2) 3 t] at m
  omega

def Excluded32 (a b c : ℕ) : Prop :=
  ∀ t, c≤t → expected a b c=expected a b t →
    ¬AllSteinerCertified a b t ∧ ¬MixedOptimalCertified a b t ∧
    ¬Certified32 a b t ∧ ¬Wide.Certified a b t ∧ ¬Wide.OddCertified a b t

theorem exclude_aligned {a b c q : ℕ} (hodd : c%2=1) (h0 : 0<L a b)
    (ha : a<q) (hq : q%3≠0) (hc : 2*q+1<c)
    (he : 3*(a*b)=3*expected a b c+q*L a b) (hm : 3*expected a b c=c*q)
    (ca : 2*expected a b c+a*L a c<2*(a*c))
    (cb : 2*expected a b c+b*L b c<2*(b*c)) : Excluded32 a b c := by
  intro t ht hf
  have et := aligned_plateau (by omega) h0 he hm ht hf
  subst t
  let r := expected a b c
  have co : 3*r+a*L a b<3*(a*b) := by
    have := Nat.mul_lt_mul_of_pos_right ha h0
    unfold r;omega
  have go := no_old_three (c:=c) co
  have ga := no_old_three (c:=b) (by unfold r;omega : 3*r+a*L a c<3*(a*c))
  have gb := no_old_three (c:=a) (by unfold r;omega : 3*r+b*L b c<3*(b*c))
  have pa := no_old_two (c:=b) ca
  have pb := no_old_two (c:=a) cb
  refine ⟨?_,?_,fails32 rfl hodd h0 ha hq he hm ca cb,?_,?_⟩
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
    · exact no_odd_nonthird hq h0 hc he hm h
    · exact pa.2 h
    · exact pb.2 h

/-- Both nonzero residues, with unbounded excess q−a=d. The odd
two-plane construction is ruled out before testing the singleton tail. -/
theorem both_gain {a b c k d : ℕ} (hd : 2≤d) (hmod : d%3≠1)
    (ha : a=4*d+6*k+1) (hb : b=20*d+24*k+4) (hc : c=24*d+42*k+9) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    Excluded32 a b c ∧ Certified33 a b c ∧ GridSpan a b c (expected a b c) := by
  let q := 5*d+6*k+1
  let r := (8*d+14*k+3)*q
  have hL : L a b=24*d+30*k+3 := by unfold L;omega
  have he : 3*(a*b)=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q := by rw [hc];unfold r;ring
  have heq : a*b*c=(a+b+c-2)*r := by
    rw [show a+b+c-2=48*d+72*k+12 by omega,ha,hb,hc];unfold r q;ring
  have hD : 0<a+b+c-2 := by omega
  have hr : expected a b c=r := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hD).mpr heq.le
    · apply Nat.le_of_mul_le_mul_left _ hD
      rw [←heq]
      exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hu : c<(a-1)*(b-1) :=
    lt_of_lt_of_le (by omega : c<2*(b-1)) (Nat.mul_le_mul_right _ (by omega))
  have ca : 2*r+a*L a c<2*(a*c) := by
    have e : 3*(2*(a*c))=3*(2*r+a*L a c)+84*d*k+42*d+144*k^2+96*k+12 := by
      rw [show L a c=28*d+48*k+8 by unfold L;omega,ha,hc];unfold r q;ring
    omega
  have cb : 2*r+b*L b c<2*(b*c) := by
    have e : 3*(2*(b*c))=3*(2*r+b*L b c)+660*d*k+330*d+792*k^2+528*k+66 := by
      rw [show L b c=44*d+66*k+11 by unfold L;omega,hb,hc];unfold r q;ring
    omega
  have hshape : 6≤a ∧ a≤b ∧ b<c ∧ L a b<c := by omega
  obtain ⟨hA,hab,hbc,hL'⟩ := hshape
  refine ⟨hA,hab,hbc,hu,hL',?_,long_regular33 hA hab hL' hr.symm (by unfold q;omega : 3≤q)
    he.le hm.ge (.inr (.inl (by omega))) (.inl (by unfold q;omega))⟩
  exact exclude_aligned (by omega) (by omega) (by unfold q;omega : a<q) (by unfold q;omega)
    (by unfold q;omega) (by rwa [hr]) (by rwa [hr]) (by rwa [hr]) (by rwa [hr])

#print axioms aligned_plateau
#print axioms no_odd_nonthird
#print axioms exclude_aligned
#print axioms both_gain
end RectangularH3.ShortPencil.Steiner.Directed.Shear
