import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_71

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 71
  r := 398
  ks := #[66,66,66,67,66,67]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],#[4,4,4,4,4,4,4,4,4,4,4,3],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[],#[(470,471),(744,745)],#[(32,33),(323,324)],#[(59,60)],#[],#[(13,14),(267,268),(345,346)]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_71
