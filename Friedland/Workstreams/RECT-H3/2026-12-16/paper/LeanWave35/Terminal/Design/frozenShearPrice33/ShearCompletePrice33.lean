import ShearSelector32
import ShearRoundedGate33
import ShearBreak32

namespace RectangularH3.ShortPencil.Steiner.Directed

def Certified33 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Certified32 a b c ∨ Shear.Gate33 a b c r ∨ Shear.Gate33 a c b r ∨ Shear.Gate33 b c a r

instance (a b c : ℕ) : Decidable (Certified33 a b c) := by unfold Certified33;infer_instance

theorem certified_grid33 {a b c : ℕ} (h : Certified33 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h
  · exact certified_grid32 h
  · exact Shear.gate_grid33 h
  · exact Boundary.Matching.swap_last (Shear.gate_grid33 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (Shear.gate_grid33 h))

theorem certified33_of_certified32 {a b c : ℕ} (h : Certified32 a b c) : Certified33 a b c :=
  .inl h

def Ready33 (a b c q r : ℕ) : Prop :=
  q≤a ∨ q%3=0 ∨
  (4≤2*a-q ∧ Ready29 a b c q r ∧ Shear.expense (2*a-q) (q-a) (b-q)≤r)
instance (a b c q r : ℕ) : Decidable (Ready33 a b c q r) := by unfold Ready33;infer_instance

theorem long_all33 {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q) (hshape : Ready33 a b c q r)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) :
    Certified33 a b c ∧ GridSpan a b c (expected a b c) := by
  subst r
  have H : Certified33 a b c := by
    by_cases h : q≤a ∨ q%3=0
    · exact .inl (long_all32 ha hab hc rfl hq h hcost hm).1
    obtain ⟨hb,hmax,_⟩ := Shear.long_limits ha hab hc rfl hm
    unfold Ready33 at hshape
    obtain ⟨hs,hR,hp⟩ := (hshape.resolve_left (fun f => h (.inl f))).resolve_left (fun f => h (.inr f))
    exact .inr (.inl (Shear.gate_iff33.mpr ⟨hab,by unfold L at hc;omega,q,
      Nat.lt_of_not_ge (fun f => h (.inl f)),hb,hmax.le,hs,hcost,hm,hR,hp⟩))
  exact ⟨H,certified_grid33 H⟩

theorem long_regular33 {a b c r q : ℕ} (ha : 6≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hR : Ready29 a b c q r)
    (h : (2*a-q)%3=1 ∨ (b-q)%3=0 ∨ 3*(a*b)+2≤3*r+q*L a b) :
    Certified33 a b c ∧ GridSpan a b c (expected a b c) := by
  apply long_all33 (by omega) hab hc hr hq _ hcost hm
  obtain ⟨hb,hmax,_⟩ := Shear.long_limits (by omega) hab hc hr hm
  by_cases hq' : q≤a
  · exact .inl hq'
  refine .inr (.inr ⟨by omega,hR,?_⟩)
  have hz : 2*a-q+2*(q-a)=q := by omega
  exact Shear.price_enough (s:=2*a-q) (d:=q-a) (f:=b-q) (a:=a) (b:=b)
    (by omega) (by omega) (by omega) (by rwa [hz]) (by rwa [hz])

#print axioms certified_grid33
#print axioms long_all33
#print axioms long_regular33
end RectangularH3.ShortPencil.Steiner.Directed


namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- The same double-cost obstruction also controls every sheared chart
with 2q≤3a. No divisibility hypothesis on the ambient parameters. -/
theorem no_shear32_alt {a b c r : ℕ} (h : 2*r+a*L a b<2*(a*b)) : ¬Gate32 a b c r := by
  intro hg
  obtain ⟨_,_,q,_,_,hx,_,_,hc,_⟩ := gate_iff32.mp hg
  have hm := Nat.mul_le_mul_right (L a b) hx
  rw [Nat.mul_assoc,Nat.mul_assoc 3] at hm
  omega

theorem no_shear32 {a b c r q : ℕ} (h0 : 0<L a b) (hq : q%3≠0)
    (he : 3*(a*b)=3*r+q*L a b) (hr : 3*r=c*q) : ¬Gate32 a b c r := by
  intro hg
  obtain ⟨_,hc,p,_,_,_,_,hp,hco,hm⟩ := gate_iff32.mp hg
  have hlo := Nat.le_of_mul_le_mul_right (show q*L a b≤p*L a b by omega) h0
  have hhi := Nat.le_of_mul_le_mul_left (show c*p≤c*q by omega) (show 0<c by omega)
  omega

theorem fails32 {a b c r q : ℕ} (hr : r=expected a b c) (hodd : c%2=1)
    (h0 : 0<L a b) (ha : a<q) (hq : q%3≠0)
    (he : 3*(a*b)=3*r+q*L a b) (hm : 3*r=c*q)
    (H' : 2*r+a*L a c<2*(a*c)) (H'' : 2*r+b*L b c<2*(b*c)) : ¬Certified32 a b c := by
  subst r
  have h1 := Nat.mul_lt_mul_of_pos_right ha h0
  rintro (h|h|h|h)
  · exact fails31 rfl hodd (by omega) H' H'' h
  · exact no_shear32 h0 hq he hm h
  · exact no_shear32_alt H' h
  · exact no_shear32_alt H'' h

/-- A perfect long format whose triple owner quota exceeds a by 3 and
cannot be rounded down even by a single label. -/
theorem gain_core33 {a b c k : ℕ} (ha : a=6*k+13) (hb : b=24*k+64) (hc : c=42*k+81) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    3*(a*b)=3*expected a b c+(6*k+16)*L a b ∧ 3*expected a b c=c*(6*k+16) ∧
    ¬Certified32 a b c := by
  let q := 6*k+16
  let r := (14*k+27)*q
  have hL : L a b=30*k+75 := by unfold L;omega
  have he : 3*(a*b)=3*r+q*L a b := by rw [hL,ha,hb];unfold r q;ring
  have hm : 3*r=c*q := by rw [hc];unfold r;ring
  have heq : a*b*c=(a+b+c-2)*r := by
    rw [show a+b+c-2=72*k+156 by omega,ha,hb,hc];unfold r q;ring
  have hd : 0<a+b+c-2 := by omega
  have hr : expected a b c=r := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).mpr heq.le
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [←heq]
      exact (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have hu : (a-1)*(b-1)=c+144*k^2+624*k+675 := by
    rw [show a-1=6*k+12 by omega,show b-1=24*k+63 by omega,hc];ring
  refine ⟨by omega,by omega,by omega,by omega,by omega,by rwa [hr],by rwa [hr],
    fails32 hr.symm (by omega) (by omega) (by unfold q;omega : a<q) (by unfold q;omega) he hm ?_ ?_⟩
  · have e : 2*(a*c)=2*r+a*L a c+48*k^2+116*k+46 := by
      rw [show L a c=48*k+92 by unfold L;omega,ha,hc];unfold r q;ring
    omega
  · have e : 2*(b*c)=2*r+b*L b c+264*k^2+836*k+352 := by
      rw [show L b c=66*k+143 by unfold L;omega,hb,hc];unfold r q;ring
    omega

#print axioms no_shear32_alt
#print axioms no_shear32
#print axioms fails32
#print axioms gain_core33
end RectangularH3.ShortPencil.Steiner.Directed.Shear


namespace RectangularH3.ShortPencil.Steiner.Directed

theorem long_gain33 {a b c k : ℕ} (ha : a=6*k+13) (hb : b=24*k+64) (hc : c=42*k+81) :
    6≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧ ¬Certified32 a b c ∧
    Certified33 a b c ∧ GridSpan a b c (expected a b c) := by
  obtain ⟨hA,hab,hbc,hu,hL,he,hm,hfail⟩ := Shear.gain_core33 ha hb hc
  exact ⟨hA,hab,hbc,hu,hL,hfail,long_regular33 hA hab hL rfl (by omega : 3≤6*k+16)
    he.le hm.ge (.inl (by omega)) (.inl (by omega))⟩

#print axioms long_gain33
end RectangularH3.ShortPencil.Steiner.Directed
