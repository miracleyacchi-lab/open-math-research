import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 20
  r := 108
  ks := #[15,15,16,15,15,16,16]
  outgoing := #[#[2,2,2,2,2,2,2],#[3,3,3,3,2,2],#[2,2],#[3,3,3],#[4,4,3,2],#[2,2,2,2],#[]]
  swaps := #[#[(91,93),(93,94)],#[],#[(92,93)],#[(101,102),(197,198)],#[],#[],#[(89,92),(91,93),(93,94)]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_20
