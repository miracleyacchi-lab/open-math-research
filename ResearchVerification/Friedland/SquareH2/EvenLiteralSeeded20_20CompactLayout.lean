import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,13,13,13,17,17,17,17,21,21,21,24,25,26,27,27,27,30,30,30,33,33,33,36,36,38,38,40,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,62,63,64,65,66,67,68,68,68,68,72,72,72,72,76,76,76,76,80,81,82,82,82,82,86,86,86,86,90,90,92,92,94,95,96,96,96,99,99,99,102,102,102,105,105,107,108,109,110,110,112,112,114,114,116,116,118,118,120,120,122,123,124,124,126,126,128,129,130,131,132,133,134,135,136,137],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,0,0,0,0,1,2,0,1,2,0,1,2,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,0,0,0,1,2,3,0,1,2,3,0,1,0,1,0,0,0,1,2,0,1,2,0,1,2,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20
