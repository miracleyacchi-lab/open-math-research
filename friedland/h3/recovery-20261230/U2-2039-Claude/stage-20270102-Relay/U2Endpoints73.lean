import U2Survive
namespace RectangularH3.U2Jan.Next
open Boundary CentralRate Submission CertificateScope
set_option maxHeartbeats 16000000
set_option maxRecDepth 38000
set_option Elab.async false

def IsEndpoint (a b c : ℕ) :=
  let R := rank a b c
  middle a b c (a*b-R) ∧ c=last a b R ∧
    c<(a-1)*(b-1) ∧ a*b-R < (a*b-R-(a+b-2))^2

theorem five_endpoint :
    IsEndpoint 5 2001 2671 ∧ Outer 5 2001 667 ∧ Low 5 2001 667 ∧ Unpaid 5 2001 667 :=
  ⟨by unfold IsEndpoint middle;dsimp only;decide +kernel,five_left⟩

theorem six_endpoint :
    IsEndpoint 6 2001 2672 ∧ Outer 6 2001 667 ∧ Low 6 2001 667 ∧ Unpaid 6 2001 667 :=
  ⟨by unfold IsEndpoint middle;dsimp only;decide +kernel,six_left⟩

theorem covered :
    ∀ a b t, Core a b t → 100*t≤43*b →
      (7≤a ∨ (a=5 ∧ 5∣expected a b (a+b-2+t)) ∨ (a=6 ∧ 3∣expected a b (a+b-2+t)) ∨
        (∃ δ, δ≤2*mass a b t-b+2 ∧ Shifted.PairOK a b t δ)) →
      GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  intro a b t co lo h
  apply lower ⟨co,lo⟩
  rintro ⟨e,fail⟩
  rcases h with big|five|six|⟨v,hv,x⟩
  · rcases e with h|h <;>omega
  · rcases e with h|h <;>omega
  · rcases e with h|h <;>omega
  exact (fail v hv x).elim

#print axioms five_endpoint
#print axioms six_endpoint
#print axioms covered
end RectangularH3.U2Jan.Next
