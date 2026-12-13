import Solver1009
open Friedland.Word.Multiplication.Solver

/-- Two little-endian bytes per residue. -/
partial def decode (b : ByteArray) (pos n : Nat) : Nat :=
  if n=0 then 0
  else if n=1 then b[pos]!.toNat + 256*b[pos+1]!.toNat
  else
    let t := n/2
    decode b pos t + ((decode b (pos+2*t) (n-t)) <<< (48*t))

def readBlock (stream : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut s := ByteArray.empty
  while s.size<n do
    let chunk ← stream.read (n-s.size).toUSize
    if chunk.isEmpty then throw (IO.userError "missing rows")
    s := s ++ chunk
  return s

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let name ← readBlock stream 2
    let n := decode name 0 1
    if n = 0 then break
    let buf ← readBlock stream (4*n*n)
    let xs := (List.range n).map (fun i => decode buf (2*n*i) n)
    let result := candidate n xs
    if result.size != n then throw (IO.userError "pivot failure")
    for i in [:n] do
      if result[i]! != decode buf (2*n*(i+n)) n then
        throw (IO.userError "inverse differs")
    IO.println s!"SAME {n}"
    (← IO.getStdout).flush
