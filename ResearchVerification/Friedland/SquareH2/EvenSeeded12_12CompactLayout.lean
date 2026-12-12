import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5],#[0,1,2,3,4,5,6,7,8,8,8,11,11,13,13,15,16,16,16,16,20,20,20,23,23,25,25,27,27,29,29,31,31,33,33,33,36,36,36,39,39,39,42,42,44,44,46,46,48,49,50],#[0,0,0,0,0,0,0,0,0,1,2,0,1,0,1,0,0,1,2,3,0,1,2,0,1,0,1,0,1,0,1,0,1,0,1,2,0,1,2,0,1,2,0,1,0,1,0,1,0,0,0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_eq : layout plan=compactLayout := by
  have h₁ : (layout plan).owners=compactLayout.owners := by decide +kernel
  have h₂ : (layout plan).groups=compactLayout.groups := by decide +kernel
  have h₃ : (layout plan).scales=compactLayout.scales := by decide +kernel
  generalize ha : layout plan=L at h₁ h₂ h₃ ⊢
  generalize hb : compactLayout=R at h₁ h₂ h₃ ⊢
  cases L
  cases R
  simp_all

#print axioms layout_eq
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
