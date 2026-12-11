import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_33

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 33
  r := 172
  ks := #[28,29,28,29,29,29]
  outgoing := #[#[3,3,3,3,3,3,3],#[2,2,2,2,2,2,2,2,2,2],#[4,4,4,4,4,2],#[3,3,3,3,3,3,2,2],#[2,2,2,2,2,2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_33
