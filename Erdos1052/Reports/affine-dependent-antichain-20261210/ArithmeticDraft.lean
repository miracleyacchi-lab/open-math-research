import Mathlib

/- Report-only arithmetic drafts. No compiler or kernel result is claimed. -/
namespace ResearchVerification.AffineDependentAntichainDraft

theorem twoAffineExpansion (C q r U J R Z d : ℤ)
    (hQ : C*q*r=Z+d) :
    C*(U*q-R)*(J*r-1)-U*J*Z =
      U*J*d-C*U*q-C*J*r*R+C*R := by
  calc
    _ = U*J*(C*q*r-Z)-C*U*q-C*J*r*R+C*R := by ring
    _ = _ := by rw [hQ]; ring

theorem remainingCut (P f R ds U Z C p : ℤ)
    (hs : C*P*p=Z+ds) (hf : f=U*ds-C*p*R) :
    P*f+R*ds=U*P*ds-R*Z := by
  calc
    _ = U*P*ds-R*(C*P*p-ds) := by rw [hf]; ring
    _ = _ := by rw [hs]; ring

theorem pureQuotientCut (C f L w M l x : ℤ)
    (hC : C=f+L*w) (hL : L=M*l) (hV : C+w=M*x) :
    M ∣ f+w := by
  refine ⟨x-l*w, ?_⟩
  calc
    _ = (C+w)-L*w := by rw [hC]; ring
    _ = _ := by rw [hV, hL]; ring

theorem decoratedQuotientCut (C f q L w M l x : ℤ)
    (hC : C=f+L*w) (hL : L=M*l) (hV : q*C+w=M*x) :
    M ∣ q*f+w := by
  refine ⟨x-q*l*w, ?_⟩
  calc
    _ = (q*C+w)-q*L*w := by rw [hC]; ring
    _ = _ := by rw [hV, hL]; ring

end ResearchVerification.AffineDependentAntichainDraft
