import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Input
import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,14,14,14,18,18,18,18,22,22,24,24,26,27,28,29,29,29,32,32,32,35,35,37,37,39,40,41,42,43,44,44,46,46,48,49,50,51,52,53,54,55,56,57,58,58,58,58,62,62,62,62,66,66,66,69,69,71,72,73,73,73,76,76,76,79,79,79,82,82,84,85,86,87,88,88,90,90,92,92,94,94,96,97,98,99,100,101,102,102,102,102,106,106,106,106,110,110,110,110,114,115,116,117,117,117,120,120,120,123,123,123,126,126,126,129,130,131,132,132,134,134,136,136,138,138,140,140,142,142,144,145,146],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,0,1,0,0,0,0,1,2,0,1,2,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,0,1,0,0,0,1,2,0,1,2,0,1,2,0,1,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0]⟩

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
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
