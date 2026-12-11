import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_46

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 46
  r := 249
  ks := #[41,41,42,41,42,42]
  outgoing := #[#[3,3,3,3,3,3,3,2],#[4,4,4,4,4,4,4,2,2],#[3,3,3,3,3,3,3],#[4,4,4,4,4,4,4,2],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[(477,478)],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_46
