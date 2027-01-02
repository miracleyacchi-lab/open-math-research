import U2Test73
import U2Advance97
namespace RectangularH3.U2Jan.Latest
open Boundary CentralRate Submission Repeat.Fill.Shared Exact73
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {a b c t : ℕ}

def Miss (a b t : ℕ) := ∀ z, checkAt a b t z=false

theorem reduce_miss (f : Miss a b t → Goal a b t) : Goal a b t := by
  by_cases e : ∃ z, checkAt a b t z=true
  · obtain ⟨z,hz⟩ := e
    exact sound hz
  exact f fun z => Bool.eq_false_iff.mpr fun h => e ⟨z,h⟩

theorem resolve (l : a+b-2≤c) (f : Miss a b (c-(a+b-2)) →
    Endpoint.Radial a b c (expected a b c)) : Endpoint.Radial a b c (expected a b c) := by
  by_cases e : Miss a b (c-(a+b-2))
  · exact f e
  apply Endpoint.equivalence.mpr
  have r := reduce_miss (a:=a) (b:=b) (t:=c-(a+b-2)) (fun h => (e h).elim)
  unfold Goal at r
  rw [Nat.add_sub_of_le l] at r
  exact r

theorem finite_iff :
    Endpoint.H2 ↔ ∀ a b c, (a,b,c)∈Advance97.rest → Narrow.Left a b c →
      Endpoint.Radial a b c (expected a b c) := Advance97.reduction

theorem short_iff :
    (∀ a b c, CertificateScope.short a b c → GridSpan a b c (expected a b c)) ↔
    (∀ a b c, ShortLeft a b c → Miss a b (c-(a+b-2)) → Endpoint.Radial a b c (expected a b c)) := by
  rw [Submission.short_iff]
  refine ⟨fun h a b c s _ => h a b c s,fun h a b c s => resolve ?_ (h a b c s)⟩
  have := s.1.1.2.2.2.2.1
  omega

theorem high_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Outer a b t → 43*b<100*t → Ordinary86 a b t →
      Miss a b t → Goal a b t) := by
  rw [Latest.central_iff]
  exact ⟨fun f a b t p o h r _ => f a b t p o h r,
    fun f a b t p o h r => reduce_miss (f a b t p o h r)⟩

theorem checked_short (hb : b≤2000) (hs : CertificateScope.short a b c)
    (old : Narrow.check a b c=false) (z : ℕ) (ok : checkAt a b (c-(a+b-2)) z=true) :
    ShortLeft a b c ∧ GridSpan a b c (expected a b c) := by
  have anti : ¬Narrow.Analytic a b c := by
    rintro ⟨_,_,u,_,v⟩
    rcases v with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;>omega
  have r := sound ok
  unfold Goal at r
  have := hs.2.2.2.2.1
  rw [Nat.add_sub_of_le (by omega : a+b-2≤c)] at r
  exact ⟨⟨⟨hs,old,anti⟩,.inl hb⟩,r⟩

theorem s5_51 :
    ShortLeft 5 51 71 ∧ GridSpan 5 51 71 (expected 5 51 71) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 6 (by decide +kernel)

#print axioms s5_51
theorem s6_51 :
    ShortLeft 6 51 72 ∧ GridSpan 6 51 72 (expected 6 51 72) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 1 (by decide +kernel)

#print axioms s6_51
theorem s7_63 :
    ShortLeft 7 63 90 ∧ GridSpan 7 63 90 (expected 7 63 90) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 30 (by decide +kernel)

#print axioms s7_63
theorem s5_120 :
    ShortLeft 5 120 175 ∧ GridSpan 5 120 175 (expected 5 120 175) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 627 (by decide +kernel)

#print axioms s5_120
theorem s6_116 :
    ShortLeft 6 116 170 ∧ GridSpan 6 116 170 (expected 6 116 170) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 441 (by decide +kernel)

#print axioms s6_116
theorem s7_143 :
    ShortLeft 7 143 210 ∧ GridSpan 7 143 210 (expected 7 143 210) :=
  checked_short (by decide) (by unfold CertificateScope.short CertificateScope.middle;dsimp only;decide +kernel)
    (by decide +kernel) 747 (by decide +kernel)

#print axioms s7_143

#print axioms low
#print axioms high_iff
#print axioms finite_iff
#print axioms short_iff
#print axioms Advance97.all_certified
#print axioms Advance97.minVol
#print axioms Advance97.first_unlisted
#print axioms Repeat.lemma810
#print axioms Repeat.lemma810_exists
#print axioms ordinary86
end RectangularH3.U2Jan.Latest
