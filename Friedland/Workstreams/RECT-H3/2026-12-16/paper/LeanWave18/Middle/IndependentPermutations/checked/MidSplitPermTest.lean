import MidFreeTest
import MidSplitTest

/-! Split packets with arbitrary owner masses, four independent 
permutations and disjointness for all five participants. -/
namespace RectangularH3.Packet.SplitPerm
open Shift Split

def apart (f q s v x i : Nat) :=
  let j := Flow.val q i
  let g := Flow.val s i
  let p := Flow.val v g
  let l := Flow.val x i
  Free.edge f q s v i && l != g && l != p && l != j && l != i

def act (w z i : Nat) := Flow.val w i - extra z i

def localTest (b c r w f z i g p j l : Nat) : Bool :=
  body b (Flow.val w i) (Flow.val w (Flow.val f i)) (act w z i)
    (off z i) (size z i) (Free.D b w f i) (extra z i) &&
  window b c r (Flow.val w g) (Flow.val w p)
    (act w z j) (off z j) (size z j) (Free.D b w f j)
    (act w z i) (off z i) (size z i) (Free.D b w f i)
    (extra z l) (Free.D b w f l)

def test (a b c w f v q u s t x y z : Nat) : Bool :=
  let r := Atlas.rank a b c
  (Mono.total (Flow.val w) a == r) &&
  Atlas.every (Flow.ok a f v) a && Atlas.every (Flow.ok a q u) a &&
  Atlas.every (Flow.ok a s t) a && Atlas.every (Flow.ok a x y) a &&
  Atlas.every (apart f q s v x) a &&
  Atlas.every (fun i => localTest b c r w f z i
    (Flow.val s i) (Flow.val v (Flow.val s i)) (Flow.val q i) (Flow.val x i)) a

def decode (a b c w : Nat) :=
  test a b c w (w/64^a) (w/64^(2*a)) (w/64^(3*a))
    (w/64^(4*a)) (w/64^(5*a)) (w/64^(6*a)) (w/64^(7*a))
    (w/64^(8*a)) (w/64^(9*a))
def probe (a b c z : Nat) :=
  if z%2 == 0 then decode a b c (z/2) else decode b a c (z/2)
def packedOK (z : Nat) : Bool := probe (z%32) (z/32%128) (z/4096%256) (z/1048576)
end RectangularH3.Packet.SplitPerm
