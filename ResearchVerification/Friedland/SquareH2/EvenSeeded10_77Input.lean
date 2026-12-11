import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_77

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 77
  r := 366
  ks := #[73,73,73,73,74]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[],#[(365,366)],#[(67,68),(421,422),(470,471)],#[(539,540)],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_77
