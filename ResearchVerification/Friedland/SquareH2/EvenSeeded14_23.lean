import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 23
  r := 128
  ks := #[18,18,18,18,19,18,19]
  outgoing := #[#[2,2,2,2,2],#[3,3,3,2],#[3,3,3,3,3],#[4,4,4,2,2],#[2,2,2],#[2,2,2,2,2,2,2,2],#[]]
  swaps := #[#[(109,110)],#[(13,14)],#[(95,96),(117,118),(135,136)],#[(58,59)],#[],#[],#[]] }

def data (i : Fin 7) := makeData plan i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) (data 0) 0 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : EvenReducedCertificate.normalized
    (layout plan) (data 1) 1 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 1) 1 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenReducedCertificate.verified
    (layout plan) (data 1) 1 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenReducedCertificate.verified
    (layout plan) (data 3) 3 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : EvenReducedCertificate.verified
    (layout plan) (data 4) 4 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized5 : EvenReducedCertificate.normalized
    (layout plan) (data 5) 5 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers5 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 5) 5 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenReducedCertificate.verified
    (layout plan) (data 5) 5 128 23 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized6 : EvenReducedCertificate.normalized
    (layout plan) (data 6) 6 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers6 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 6) 6 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : EvenReducedCertificate.verified
    (layout plan) (data 6) 6 128 23 (by decide) (by decide)=true := by
  decide +kernel

theorem square_23 : BoundedSquare 14 23 := by
  apply bounded_of_plan 7 23 128 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
    · exact normalized6
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
    · exact covers6
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6

#print axioms square_23

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23
