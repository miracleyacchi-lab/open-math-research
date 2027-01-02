import GapChecker78
open RectangularH3.U2Jan.Box78

def main (args:List String) : IO Unit := do
  let [path] := args | throw (IO.userError "one input path required")
  let input ← IO.FS.Handle.mk path .read
  let mut ct:=0
  let mut prev:=0
  let mut aHit:=0
  let mut bHit:=0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [some a, some b, some c, some r] :=
        (line.trimAscii.toString.splitOn ",").map String.toNat? |
      throw (IO.userError s!"invalid line {ct+1}")
    unless test a b c r do throw (IO.userError s!"rejected row {ct+1}")
    let key:=(a*32768+b)*1048576+r
    unless prev<key do throw (IO.userError s!"duplicate or descending key {ct+1}")
    prev:=key
    if byAxis a b c r then aHit:=aHit+1
    if byAxis b a c r then bHit:=bHit+1
    ct:=ct+1
  IO.println s!"Lean arithmetic replay OK, count {ct}, first axis {aHit}, second axis {bHit}"
  unless ct=571886 ∧ aHit=263008 ∧ bHit=308878 do throw (IO.userError "wrong count")

