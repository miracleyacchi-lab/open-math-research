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

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_33
