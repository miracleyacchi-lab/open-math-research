import U2Advance109
import U2Assembly77
import U2Wider48
import U2ShortRegular
import U2United

namespace RectangularH3.U2Jan.Front109
open Boundary Submission CentralRate
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000
variable {a b c t : ℕ}

theorem finite_iff :
    Endpoint.H2 ↔ ∀ a b c, (a,b,c)∈Advance109.rest → Narrow.Left a b c →
      Endpoint.Radial a b c (expected a b c) := Advance109.reduction

def Small (a b c : ℕ) :=
  let t := c-(a+b-2)
  ShortLeft a b c ∧ (b≤2000 ∨ t*t<14*b) ∧ Latest.Miss a b t

theorem short_iff :
    (∀ a b c, CertificateScope.short a b c → GridSpan a b c (expected a b c)) ↔
    (∀ a b c, Small a b c → Endpoint.Radial a b c (expected a b c)) := by
  rw [Latest.short_iff]
  refine ⟨fun h x y w e => h x y w e.1 e.2.2,?_⟩
  intro h a b c s miss
  by_cases easy : b≤2000 ∨ (c-(a+b-2))*(c-(a+b-2))<14*b
  · exact h a b c ⟨s,easy,miss⟩
  exact Endpoint.equivalence.mpr (Short73.from_short s.1.1 (by omega) (by omega))

def Upper (a b t : ℕ) :=
  Outer a b t ∧ 48*b<100*t ∧ b<2*t+92 ∧ High77.Returns a b t ∧ Latest.Miss a b t

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Upper a b t → Goal a b t) := by
  constructor
  · exact fun h a b t p r => h a b t p r.1.1 r.1.2.1
  intro f
  apply (Latest.high_iff P).mpr
  intro a b t p o frac ord missing
  by_cases hit : 100*t≤48*b ∨ 2*t+92≤b
  · exact Wider.above43 o.1.1 o.1.2.1 o.1.2.2.1 frac hit
  exact f a b t p ⟨o,by omega,by omega,High77.of_joint (High77.joint_of_ordinary o.1.1 o.1.2.1 ord),missing⟩

theorem miss_of_size (bad : mass a b t<3*(2*mass a b t-b+2)+2) : Latest.Miss a b t := by
  intro z
  apply Bool.eq_false_iff.mpr
  intro x
  have h := (Exact73.unpack (Bool.and_eq_true_iff.mp x).2).1
  exact Nat.not_le.mpr bad h

theorem upper_example : Upper 8 20000 13337 :=
  ⟨Submission.examples.2.2.1,by decide,by decide,High77.returns8,miss_of_size (by decide +kernel)⟩

theorem small_example : Small 8 41 78 :=
  ⟨Submission.examples.1,.inl (by decide),miss_of_size (by decide +kernel)⟩

#print axioms finite_iff
#print axioms short_iff
#print axioms central_iff
#print axioms upper_example
#print axioms small_example
#print axioms Advance109.all_certified
#print axioms Advance109.minVol
#print axioms Advance109.first_unlisted
#print axioms Wider.up_to48
#print axioms Wider.near
#print axioms Short73.from_short
#print axioms High77.joint
#print axioms Repeat.lemma810
#print axioms Repeat.lemma810_exists
#print axioms High77.incidence
#print axioms High77.motion
#print axioms High77.two_limits
#print axioms High77.restore54
#print axioms High77.Entry.fast_value
#print axioms High77.Assembly.restore
#print axioms High77.returns
#print axioms LowLayout.grid_all
end RectangularH3.U2Jan.Front109
