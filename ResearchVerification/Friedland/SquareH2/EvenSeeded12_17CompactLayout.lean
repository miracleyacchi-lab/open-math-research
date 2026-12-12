import ResearchVerification.Friedland.SquareH2.EvenSeeded12_17Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_17
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,13,15,15,17,18,19,20,21,22,23,24,25,26,26,28,28,30,30,32,32,34,35,36,37,38,39,39,41,41,43,43,45,45,47,47,49,49,51,52,52,52,55,55,55,58,58,60,60,62,63,64,65,65,65,68,68,68,71,71,71,74,74,76,77,78],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,0,1,2,0,1,0,1,0,0,0,0,1,2,0,1,2,0,1,2,0,1,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_17
