import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_70

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 70
  r := 392
  ks := #[65,65,66,65,65,66]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],#[]]
  swaps := #[#[(284,285),(318,319),(620,621)],#[],#[(93,94)],#[(191,192)],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_70
