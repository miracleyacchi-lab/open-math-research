import ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

/-! Exact finite integer data decoding. The encoding is an input format,
not an oracle: each subsequent rank proof checks the actual decoded matrix. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreLiteralCodec

def decode (n : ℕ) (chunks : Array ℕ) : Array ℤ := Id.run do
  let mut out : Array ℤ := #[]
  for c in chunks do
    let mut v := c
    for _ in [:min 128 (n-out.size)] do
      out := out.push ((v % 1024 : ℕ) : ℤ)
      v := v / 1024
  return out

end ResearchVerification.Friedland.SquareH2.HeadCoreLiteralCodec
