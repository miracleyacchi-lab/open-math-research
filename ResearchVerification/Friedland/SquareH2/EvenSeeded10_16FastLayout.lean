import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
open EvenSeededReduced EvenLiteralCertificate
def literalLayout : Layout := {
  owners := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4]
  groups := #[0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,15,15,15,18,18,18,21,21,21,24,25,25,25,28,28,28,31,31,31,34,35,36,37,38,38,40,40,42,42,44,44,46,46,48,48,50,51,51,53,53,55,55,57,58,59,60,61,62,63]
  scales := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,1,2,0,1,2,0,1,2,0,0,1,2,0,1,2,0,1,2,0,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,0,0,0,0,0] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_eq : layout plan=literalLayout := by
  have h₁ : (layout plan).owners=literalLayout.owners := by decide +kernel
  have h₂ : (layout plan).groups=literalLayout.groups := by decide +kernel
  have h₃ : (layout plan).scales=literalLayout.scales := by decide +kernel
  generalize ha : layout plan=L at h₁ h₂ h₃ ⊢
  generalize hb : literalLayout=R at h₁ h₂ h₃ ⊢
  cases L
  cases R
  simp_all

#print axioms layout_eq
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
