import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 26
  r := 131
  ks := #[21,22,22,22,22,22]
  outgoing := #[#[3,3,3,3,3,3,2,2],#[3,3,3,3,3],#[2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2],#[],#[]]
  swaps := #[#[(251,252)],#[],#[(144,145)],#[],#[],#[(145,146)]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_26
