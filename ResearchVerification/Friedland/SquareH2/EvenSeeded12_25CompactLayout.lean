import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,20,20,20,24,24,24,24,28,28,28,28,32,32,34,34,36,37,38,39,40,41,41,41,44,44,44,47,47,47,50,50,50,53,53,53,56,56,58,59,60,61,62,62,62,65,65,65,68,68,68,71,71,71,74,75,76,77,78,79,80,81,82,83,83,85,85,87,87,89,89,91,91,93,93,95,95,97,97,99,100,101,102,103,104,104,106,106,108,108,110,110,112,113,114,115,116,117,118,119,120,121,122,123,124],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,0,1,0,1,0,0,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,0,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
