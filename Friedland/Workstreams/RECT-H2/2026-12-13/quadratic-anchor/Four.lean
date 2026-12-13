import BitGroup
namespace Friedland.Binary.Four
structure Table where
  a0 : Array Point
  a1 : Array Point
  both : Array Point
def joined (P : Table) (r : ℕ) : Bool :=
  (List.range r).all fun i =>
    let x := point P.a0 i
    let y := point P.a1 i
    let z := point P.both i
    decide (x.1 &&& y.1 = 0 ∧ x.2.1 &&& y.2.1 = 0 ∧ x.2.2 &&& y.2.2 = 0 ∧
      z.1=x.1 ||| y.1 ∧ z.2.1=x.2.1 ||| y.2.1 ∧ z.2.2=x.2.2 ||| y.2.2)
def bin (a b c : ℕ) (P : Table) (k : ℕ) :=
  let x := row a b c P.a0 (k/2)
  let y := row a b c P.a1 (k/2)
  let z := row a b c P.both (k/2)
  if k%2=0 then (x ^^^ y)+((x ^^^ z) <<< (a*(b*c)))
  else (x ^^^ z)+((y ^^^ z) <<< (a*(b*c)))

def check (a b c r : ℕ) (P : Table) (m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  joined P r && decide (m ≤ (r*d)*2) && sweep (w+w) (line (w+w) ((r*d)*2)) m
    (groupRows (w+w) (d*2) (bin a b c P) r 0) op 0
end Friedland.Binary.Four
