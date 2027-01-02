import U2LowDiv
import U2Advance
namespace RectangularH3.U2Jan.Next
open Boundary CentralRate Submission
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {a b t : ℕ}

def Unpaid (a b t : ℕ) : Prop :=
  let R := expected a b (a+b-2+t)
  ((a=5 ∧ ¬5∣R) ∨ (a=6 ∧ ¬3∣R)) ∧
  ∀ δ, δ≤2*mass a b t-b+2 → ¬ Shifted.PairOK a b t δ

theorem lower (w : LowLayout.Active a b t) (h : Unpaid a b t → Goal a b t) : Goal a b t := by
  by_cases hit : ∃ δ, δ≤2*mass a b t-b+2 ∧ Shifted.PairOK a b t δ
  · obtain ⟨δ,q,e⟩ := hit
    exact Shifted.pair_grid ⟨w,q⟩ e
  have fail : ∀δ,δ≤2*mass a b t-b+2 → ¬ Shifted.PairOK a b t δ :=
    fun d le e => hit ⟨d,le,e⟩
  have lo := w.core.1
  rcases (show a=5 ∨ a=6 ∨ 7≤a by omega) with rfl|rfl|big
  · by_cases dv : 5∣expected 5 b (5+b-2+t)
    · exact Shifted.five w dv
    exact h ⟨.inl ⟨rfl,dv⟩,fail⟩
  · by_cases dv : 3∣expected 6 b (6+b-2+t)
    · exact Shifted.six w dv
    exact h ⟨.inr ⟨rfl,dv⟩,fail⟩
  exact LowLayout.grid78 w big

/-- The expensive low-geometric obligation is removed on the whole
    7,8 range, on the periodic families and on all successful shifts. -/
theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Middle a b t → Unpaid a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → Low a b t → Unpaid a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → High a b t → Goal a b t) := by
  rw [Submission.central_iff]
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨fun a b t p e _=>f a b t p e,fun a b t p e l _=>g a b t p e l,h⟩
  rintro ⟨f,g,h⟩
  exact ⟨fun a b t p e=>lower ⟨e.1.1,e.2.2.2.2.1⟩ (f a b t p e),
    fun a b t p e l=>lower ⟨e.1,l.1⟩ (g a b t p e l),h⟩

theorem low_witness : Outer 7 20000 6668 ∧ Low 7 20000 6668 ∧ Goal 7 20000 6668 :=
  ⟨Submission.examples.2.1.1,Submission.examples.2.1.2,LowLayout.sample_grid⟩

theorem finite_iff :
    Endpoint.H2 ↔ ∀ a b c, (a,b,c)∈Advance.rest → Narrow.Left a b c →
      Endpoint.Radial a b c (expected a b c) := Advance.reduction
theorem short_iff :
    (∀ a b c, CertificateScope.short a b c → GridSpan a b c (expected a b c)) ↔
    (∀ a b c, ShortLeft a b c → Endpoint.Radial a b c (expected a b c)) := Submission.short_iff

#print axioms Advance.all_certified
#print axioms Advance.minVol
#print axioms Advance.first_unlisted
#print axioms finite_iff
#print axioms short_iff
#print axioms central_iff
#print axioms low_witness
#print axioms Repeat.lemma810
#print axioms Repeat.lemma810_exists
#print axioms Interpolate.simultaneous_free
#print axioms Relay.Plan.separated
#print axioms Relay.Plan.Seats.local_full
#print axioms LowLayout.tests
#print axioms LowLayout.grid78
#print axioms Shifted.pair_grid
#print axioms Shifted.five
#print axioms Shifted.six
#print axioms Shifted.change_works
end
end RectangularH3.U2Jan.Next
