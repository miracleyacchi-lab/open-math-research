import U2WholeLow
import U2Global86
namespace RectangularH3.U2Jan.Latest
open Boundary CentralRate Submission Repeat.Fill.Shared
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {a b t : ℕ}

/-- The entire lower part of the central band. No Edge, congruence,
    slack, local rank, or geometric assumptions are needed. -/
theorem low (co : Core a b t) (h : 100*t≤43*b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) :=
  LowLayout.grid_all ⟨co,h⟩

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Outer a b t → 43*b<100*t → Ordinary86 a b t → Goal a b t) := by
  rw [Repeat.Fill.Shared.central_iff]
  exact ⟨fun h => h.2.2,fun h =>
    ⟨fun _ _ _ _ e _ => low e.1.1 e.2.2.2.2.1,fun _ _ _ _ e l _ => low e.1 l.1,h⟩⟩

theorem two_endpoints :
    (Next.IsEndpoint 5 2001 2671 ∧ Next.Unpaid 5 2001 667 ∧
      GridSpan 5 2001 2671 (expected 5 2001 2671)) ∧
    (Next.IsEndpoint 6 2001 2672 ∧ Next.Unpaid 6 2001 667 ∧
      GridSpan 6 2001 2672 (expected 6 2001 2672)) := by
  obtain ⟨e5,w5,l5,u5⟩ := Next.five_endpoint
  obtain ⟨e6,w6,l6,u6⟩ := Next.six_endpoint
  exact ⟨⟨e5,u5,low w5.1 l5.1⟩,⟨e6,u6,low w6.1 l6.1⟩⟩

theorem further_example : GridSpan 5 2001 2674 (expected 5 2001 2674) :=
  low (a:=5) (b:=2001) (t:=670) (by unfold Core;decide +kernel) (by decide)

#print axioms low
#print axioms central_iff
#print axioms two_endpoints
#print axioms further_example
#print axioms ordinary86
#print axioms Repeat.lemma810
#print axioms Repeat.lemma810_exists
end
end RectangularH3.U2Jan.Latest
