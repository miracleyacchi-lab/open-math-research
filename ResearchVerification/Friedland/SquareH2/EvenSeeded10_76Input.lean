import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_76

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 76
  r := 361
  ks := #[72,72,72,72,73]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[(124,125),(222,223)],#[(351,352)],#[(255,256)],#[],#[(85,86)]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_76
