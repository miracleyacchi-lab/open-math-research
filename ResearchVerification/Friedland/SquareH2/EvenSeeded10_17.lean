import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 17
  r := 69
  ks := #[13,14,14,14,14]
  outgoing := #[#[3,3,3,3],#[3,3,2,2],#[2,2,2,2],#[],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 69 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=69) (m:=17)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) (data 0) 0 69 17 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : EvenReducedCertificate.normalized
    (layout plan) (data 1) 1 69 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : EvenReducedCertificate.covers (r:=69) (m:=17)
    (layout plan) (data 1) 1 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenReducedCertificate.verified
    (layout plan) (data 1) 1 69 17 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 69 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=69) (m:=17)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 69 17 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 69 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=69) (m:=17)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenReducedCertificate.verified
    (layout plan) (data 3) 3 69 17 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 69 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=69) (m:=17)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : EvenReducedCertificate.verified
    (layout plan) (data 4) 4 69 17 (by decide) (by decide)=true := by
  decide +kernel

theorem square_17 : BoundedSquare 10 17 := by
  apply bounded_of_plan 5 17 69 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4

#print axioms square_17

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
