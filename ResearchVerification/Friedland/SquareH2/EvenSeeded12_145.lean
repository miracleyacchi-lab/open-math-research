import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 145
  r := 841
  ks := #[140,140,140,140,140,141]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[(527,528),(541,542),(1043,1044)],#[(1100,1101)],#[(141,142)],#[(1145,1146),(1285,1286)],#[(847,848)],#[(768,769),(1127,1128)]] }

def data (i : Fin 6) := makeData plan i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) (data 0) 0 841 145 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : EvenReducedCertificate.normalized
    (layout plan) (data 1) 1 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 1) 1 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenReducedCertificate.verified
    (layout plan) (data 1) 1 841 145 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 841 145 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenReducedCertificate.verified
    (layout plan) (data 3) 3 841 145 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : EvenReducedCertificate.verified
    (layout plan) (data 4) 4 841 145 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized5 : EvenReducedCertificate.normalized
    (layout plan) (data 5) 5 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers5 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 5) 5 (by decide) (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenReducedCertificate.verified
    (layout plan) (data 5) 5 841 145 (by decide) (by decide)=true := by
  decide +kernel

theorem square_145 : BoundedSquare 12 145 := by
  apply bounded_of_plan 6 145 841 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5

#print axioms square_145

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
