import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 23
  r := 128
  ks := #[18,18,18,18,19,18,19]
  outgoing := #[#[2,2,2,2,2],#[3,3,3,2],#[3,3,3,3,3],#[4,4,4,2,2],#[2,2,2],#[2,2,2,2,2,2,2,2],#[]]
  swaps := #[#[(109,110)],#[(13,14)],#[(95,96),(117,118),(135,136)],#[(58,59)],#[],#[],#[]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23
