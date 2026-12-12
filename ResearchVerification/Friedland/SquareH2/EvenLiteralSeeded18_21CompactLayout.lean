import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,17,17,19,19,21,21,23,24,25,26,27,28,29,30,30,30,33,33,33,36,36,38,38,40,41,42,43,44,45,45,45,48,48,48,51,51,51,54,54,54,57,58,59,60,60,60,60,64,64,64,64,68,68,68,71,71,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,91,93,93,95,95,97,97,99,100,101,102,103,104,105,106,106,106,109,109,109,112,112,114,114,116,117,118,119,120,121,121,121,124,124,124,127,127,127,130,130,130,133,134,135,136],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,2,0,1,2,0,1,0,1,0,0,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,0,0,0,1,2,3,0,1,2,3,0,1,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,2,0,1,2,0,1,0,1,0,0,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21
