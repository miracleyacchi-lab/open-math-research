import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_33

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 8
  m := 33
  r := 121
  ks := #[30,30,30,31]
  outgoing := #[#[2,2,2,2,2,2,2,2],#[3,3,3,3,3,2],#[3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[],#[],#[],#[]] }

def data (i : Fin 4) := makeData plan i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 121 33 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=121) (m:=33)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) (data 0) 0 121 33 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : EvenReducedCertificate.normalized
    (layout plan) (data 1) 1 121 33 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : EvenReducedCertificate.covers (r:=121) (m:=33)
    (layout plan) (data 1) 1 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenReducedCertificate.verified
    (layout plan) (data 1) 1 121 33 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 121 33 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=121) (m:=33)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 121 33 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 121 33 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=121) (m:=33)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenReducedCertificate.verified
    (layout plan) (data 3) 3 121 33 (by decide) (by decide)=true := by
  decide +kernel

theorem square_33 : BoundedSquare 8 33 := by
  apply bounded_of_plan 4 33 121 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3

#print axioms square_33

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_33
