import MidSplitPermTest
import MidClipTest

/-! Three currents sharing one row space. Packets reserve their evaluation
row first; remaining derivatives are truncated only when the row is full. -/
namespace RectangularH3.Packet.SplitClip
open Shift Split

def firstRoom (k l r n : Nat) := min l (k-min r 1-min n 1)
def secondRoom (k l r n : Nat) := min r (k-firstRoom k l r n-min n 1)
def lastRoom (k l r n : Nat) := min n (k-firstRoom k l r n-secondRoom k l r n)

def digit (v i : Nat) := v/(256^i)%256

def validLoc (n e u v : Nat) :=
  Atlas.every (fun i => Nat.blt (digit u i) e && digit v (digit u i) == i) n

def auxWidth (n y u v z : Nat) :=
  if Nat.blt (digit v z) n && digit u (digit v z) == z then y+1 else 0

def leftCredit (k e m h t d M H T D n y u v j : Nat) :=
  let z := Clip.posL m h t j
  firstRoom k (Clip.sizeL m h t d z) (Clip.sizeR M H T D (e-1-z))
    (auxWidth n y u v z) - 1

def rightCredit (k e m h t d M H T D n y u v j : Nat) :=
  let z := e-1-Clip.posR M H j
  secondRoom k (Clip.sizeL m h t d z) (Clip.sizeR M H T D (e-1-z))
    (auxWidth n y u v z) - 1

def auxCredit (k e m h t d M H T D n y u v j : Nat) :=
  let z := digit u j
  lastRoom k (Clip.sizeL m h t d z) (Clip.sizeR M H T D (e-1-z))
    (auxWidth n y u v z) - 1

def localWindow (b c r s p m h t d M H T D n y u v : Nat) : Bool :=
  let k := b-s
  let e := c-s-p
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  Nat.ble m e && Nat.ble M e && Nat.ble 3 k && validLoc n e u v &&
  Nat.ble (k*e) (r-s-p+ (Mono.total (leftCredit k e m h t d M H T D n y u v) m +
    Mono.total (rightCredit k e m h t d M H T D n y u v) M +
    Mono.total (auxCredit k e m h t d M H T D n y u v) n))

def localCheck (b c r w f z i g p j l u v : Nat) : Bool :=
  body b (Flow.val w i) (Flow.val w (Flow.val f i)) (SplitPerm.act w z i)
    (off z i) (size z i) (Free.D b w f i) (extra z i) &&
  localWindow b c r (Flow.val w g) (Flow.val w p)
    (SplitPerm.act w z j) (off z j) (size z j) (Free.D b w f j)
    (SplitPerm.act w z i) (off z i) (size z i) (Free.D b w f i)
    (extra z l) (Free.D b w f l) u v

def test (a b c w f v q u s t x y z aux : Nat) : Bool :=
  let r := Atlas.rank a b c
  let B := 256^c
  (Mono.total (Flow.val w) a == r) &&
  Atlas.every (Flow.ok a f v) a && Atlas.every (Flow.ok a q u) a &&
  Atlas.every (Flow.ok a s t) a && Atlas.every (Flow.ok a x y) a &&
  Atlas.every (SplitPerm.apart f q s v x) a &&
  Atlas.every (fun i => localCheck b c r w f z i
    (Flow.val s i) (Flow.val v (Flow.val s i)) (Flow.val q i) (Flow.val x i)
    (aux/B^(2*i)%B) (aux/B^(2*i+1)%B)) a

def decode (a b c w : Nat) :=
  test a b c w (w/64^a) (w/64^(2*a)) (w/64^(3*a))
    (w/64^(4*a)) (w/64^(5*a)) (w/64^(6*a)) (w/64^(7*a))
    (w/64^(8*a)) (w/64^(9*a)) (w/64^(12*a))
def probe (a b c z : Nat) :=
  if z%2 == 0 then decode a b c (z/2) else decode b a c (z/2)
def packedOK (z : Nat) : Bool := probe (z%32) (z/32%128) (z/4096%256) (z/1048576)
end RectangularH3.Packet.SplitClip
