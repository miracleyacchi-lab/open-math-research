import MidMaskTest
namespace RectangularH3.Packet.Split
open Shift Rotor

def size (z i : Nat) := z/(262144^i)%64
def off (z i : Nat) := z/(262144^i)/64%64
def extra (z i : Nat) := z/(262144^i)/4096%64
def active (a r z i : Nat) := mass a r i - extra z i

def capacity (e k m h t d m' h' t' d' n y : Nat) : Bool :=
  Nat.ble n e && (n == 0 || Nat.ble (y+1) k) &&
  ((Nat.ble m (e-n) && Nat.ble m' (e-n) &&
    Mask.limits m h t d m' h' t' d' (e-n) k) ||
   (Nat.ble m e && Nat.ble m' e && Nat.ble (y+1) k &&
    Mask.limits m h t d m' h' t' d' e (k-(y+1))))

def window (b c r s p m h t d m' h' t' d' n y : Nat) : Bool :=
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  capacity (c-s-p) (b-s) m h t d m' h' t' d' n y &&
  Nat.ble ((b-s)*(c-s-p)+Mask.bill m h t d)
    (r-s-p+m*d+Mask.bill m' h' t' d'+n*y)

def body (b M p m h t d n : Nat) :=
  Nat.ble p b && (M == b-p+d) && (m+n == M) &&
  Nat.blt d m && Nat.ble (h+t) d && (n == 0 || Nat.blt d n)

def tick (a b c r f q p s u z i : Nat) :=
  let j := stepBy a q i
  let g := stepBy a s i
  let v := stepBy a u i
  body b (mass a r i) (mass a r (stepBy a f i)) (active a r z i)
    (off z i) (size z i) (degree a b r f i) (extra z i) &&
  window b c r (mass a r g) (mass a r (stepBy a p i))
    (active a r z j) (off z j) (size z j) (degree a b r f j)
    (active a r z i) (off z i) (size z i) (degree a b r f i)
    (extra z v) (degree a b r f v)

def check (a b c f q p s u z : Nat) :=
  legal a f q p s && Nat.blt 0 u && Nat.blt u a && u != p && u != s && u != q &&
  Atlas.every (tick a b c (Atlas.rank a b c) f q p s u z) a

def decode (a b c z : Nat) :=
  let f := z/2%64
  let q := z/128%64
  let s := z/8192%64
  let w := z/524288%64
  check a b c f q ((s+a-f)%a) s ((s+a-w)%a) (z/33554432)
def probe (a b c z : Nat) :=
  if z%2 == 0 then decode a b c z else decode b a c z

def packedOK (z : Nat) := probe (z%32) (z/32%128) (z/4096%256) (z/1048576)
end RectangularH3.Packet.Split
