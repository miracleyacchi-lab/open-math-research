import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_25

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 25
  r := 125
  ks := #[20,21,21,21,21,21]
  outgoing := #[#[4,4,4,2,2],#[3,3,3,3,3,2],#[3,3,3,3],#[2,2,2,2,2,2,2,2],#[2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[],#[(97,98),(151,152)]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
