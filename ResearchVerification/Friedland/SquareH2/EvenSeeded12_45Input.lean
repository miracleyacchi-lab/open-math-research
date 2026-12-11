import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_45

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 45
  r := 243
  ks := #[40,41,40,41,40,41]
  outgoing := #[#[3,3,3,3,3,3,3,2],#[],#[3,3,3,3,3,3,3,2],#[],#[3,3,3,3,3,3,3,2],#[]]
  swaps := #[#[],#[],#[(72,73),(224,225)],#[(103,104),(323,324)],#[(70,71),(250,251)],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_45
