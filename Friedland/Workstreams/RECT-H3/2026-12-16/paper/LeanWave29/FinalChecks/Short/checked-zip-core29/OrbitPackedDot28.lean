import OrbitFiveCore28

/-! Pack prototype entries along the inner dimension. Multiplication
by the reversed, packed coefficient vector places the required dot
product at the last lane of each block. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Binary (checkRange checked)
open FastBinary (Tree word)

def fill (w n : Nat) := ((1 <<< (12*n))-1) / 4095 * w

def centers (r n : Nat) :=
  (((1 <<< (12*r*n))-1) / ((1 <<< (12*r))-1)) * (4095 <<< (12*(r-1)))

def dual (u v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 4096 * dual u v t + u t * v t

def full (l : Layout) (d : Data) (a b c s i j k r : Nat) : Nat :=
  let x := fun t => coeff d.x l.ax a s t i
  let y := fun t => coeff d.y l.ay b s t j
  let z := fun t => coeff d.z l.az c s t k
  d.u.at i * dual y z r + d.v.at j * dual x z r + d.w.at k * dual x y r

def validZip (d : Data) (a b c r : Nat) : Bool :=
  (((d.shortMask == fill 7 (r*d.cols)) &&
    (d.longMask == fill 511 (r*d.cols))) &&
    (treeValid d.u a 1 d.shortMask && treeValid d.v b 1 d.shortMask)) &&
    treeValid d.w c 1 d.shortMask

def rowZip (l : Layout) (d : Data) (a b c s f n h j k : Nat) : Bool :=
  let i := rowI l n h j k
  if i < a then
    let t := read d.encoder (j+b*k)
    let r := s+f
    (decide (t < d.cols) && (read d.decoder t == j+b*k)) &&
      Lanes.ok (full l d a b c s i j k r &&& centers r d.cols) (r*t+(r-1)) d.longMask
  else true

def acceptedZip (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  validZip d a b c (s+f) &&
    checkRange (fun k => checkRange (fun j => rowZip l d a b c s f n h j k) b) c

end RectangularH3.OrbitFixed28.Five.Packed
