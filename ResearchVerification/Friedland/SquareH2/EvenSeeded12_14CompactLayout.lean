import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5],#[0,1,2,3,4,5,6,7,8,9,10,10,12,12,14,14,16,16,18,19,20,20,20,23,23,23,26,26,28,28,30,30,30,30,34,34,34,34,38,39,40,41,41,43,43,45,45,47,48,49,50,51,51,51,54,54,54,57,57,59,60,61],#[0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,1,2,0,1,2,0,1,0,1,0,1,2,3,0,1,2,3,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,2,0,1,2,0,1,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
