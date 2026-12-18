import Mathlib

namespace RectangularH3.ElevenCore

def digit36 (c : Char) : Nat :=
  if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def decodeRow (s : String) : Array Nat := Id.run do
  let a := s.toList.toArray
  let mut out := #[]
  for i in [:a.size / 2] do
    out := out.push (36 * digit36 a[2*i]! + digit36 a[2*i+1]!)
  return out

def decodedMatrix (N : Nat) (rows : Array String) :
    Matrix (Fin N) (Fin N) (ZMod 1009) :=
  let data := rows.map decodeRow
  fun i j => (data[i.val]![j.val]! : Nat)

theorem decode_example : decodeRow "00010z10s0" = #[0,1,35,36,1008] := by decide

end RectangularH3.ElevenCore
