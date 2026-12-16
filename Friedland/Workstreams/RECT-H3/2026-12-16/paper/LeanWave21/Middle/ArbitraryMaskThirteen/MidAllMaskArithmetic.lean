import MidFreeTest

/-! Raw width for a pure (d)-core using arbitrary binary colours. The
first (d) other labels are taken in order. Index (k) contributes at
the colour of `min k v`; reserve one ordinary row for every evaluation. -/
namespace RectangularH3.Packet.AllMask
open Shift Rotor

def bit (q i : Nat) : Bool := q.testBit i

def width (d q v : Nat) (s : Bool) : Nat :=
  Mono.total (fun i => if bit q (min i v)=s then 1 else 0) d

def digit (q i : Nat) : Nat := q/(256^i)%256

def valid (m e u v : Nat) : Bool :=
  Atlas.every (fun i => Nat.blt (digit u i) e && digit v (digit u i) == i) m

def load (m d q u v z : Nat) (s : Bool) : Nat :=
  let i := digit v z
  if Nat.blt i m && digit u i == z then width d q i s+1 else 0

def recv (b c r s p m d q U V M D Q u v : Nat) : Bool :=
  let k := b-s
  let e := c-s-p
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  valid m e U V && valid M e u v &&
  Atlas.every (fun z => Nat.ble (load m d q U V z false + load M D Q u v z true) k) e &&
  Nat.ble (k*e) (r-s-p + (Mono.total (fun i => width d q i false) m +
    Mono.total (fun i => width D Q i true) M))

def emit (b m p d : Nat) : Bool :=
  Nat.ble p b && (m == b-p+d) && Nat.blt d m

def shift (a f i : Nat) : Nat := (i+f)%a

def mask (bag i : Nat) := bag/(2^64)^i%(2^64)

def test (a b c f q s codes : Nat) (idx : Nat → Nat) : Bool :=
  let r := Atlas.rank a b c
  let M := mass a r
  let d := Rotor.degree a b r f
  let i₀ := (s+a-f)%a
  Rotor.legal a f q i₀ s && Atlas.every (fun i =>
    let j := shift a q i
    let g := shift a s i
    let p := shift a i₀ i
    emit b (M i) (M (shift a f i)) (d i) &&
      recv b c r (M g) (M p) (M j) (d j) (mask codes j)
        (idx (4*i)) (idx (4*i+1))
        (M i) (d i) (mask codes i) (idx (4*i+2)) (idx (4*i+3))) a

end RectangularH3.Packet.AllMask
