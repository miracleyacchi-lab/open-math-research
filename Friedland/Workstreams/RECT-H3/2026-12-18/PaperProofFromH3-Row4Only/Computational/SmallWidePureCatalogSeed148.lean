import NearScan134
import LowDeficitInterval127

namespace RectangularH3.SmallWide.Seed148
open RectangularH3.SmallWide.Near134 RectangularH3.LowDeficit127
open EarlyTransport46
open scoped Nat
abbrev Point148 := Nat × Nat × Nat × Nat

/-- Extraction only. Catalog proofs will test just the recorded offset,
not repeat the offset search inside the kernel. -/
def smallWideSuccessful148 (bLo bCount : ℕ) : List Point148 := Id.run do
  let mut ans := []
  for an in List.range 12 do
    let n := an+12
    let a := n+1
    for bi in List.range bCount do
      let b := bLo+bi
      let l := a+b-2
      for j in List.range (l-10) do
        let c := l+5+j
        if 3*b < deficit a b c then
          let e := deficit a b c
          let endC := min (liveHi a b e) (2*l-6)
          if c = endC then
            match selectPure (n:=n) b c with
            | none => pure ()
            | some k => ans := (a,b,c,k.val)::ans
  return ans.reverse
#eval IO.println ("CATALOG148 " ++ reprStr (smallWideSuccessful148 65 4))
end RectangularH3.SmallWide.Seed148
