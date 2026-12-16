import PacketLowerAtlas

/-!
# Compact arithmetic checker for a rotated plan

Each base-4096 digit encodes t+64n. This is a witness encoding only:
the width, remainder and all constraints are recalculated, not asserted.
-/
namespace RectangularH3.Packet.Shift

def step (a i : Nat) := (i+1)%a
def mass (a r i : Nat) := ((i+1)*r)/a - (i*r)/a
def redSize (code i : Nat) := (code / (4096^i))%64
def monoSize (code i : Nat) := (code / (4096^i) / 64)%64
def blueSize (a r code i : Nat) := mass a r i - redSize code i - monoSize code i
def deg (a b r i : Nat) := mass a r i + mass a r (step a i) - b

def bodyOK (b m p t u n d : Nat) : Bool :=
  (t+u+n == m) && Nat.ble p b && (m == b-p+d) && Nat.ble (d+1) (t+u) &&
  Nat.ble t d && (n == 0 || Nat.ble (d+1) n)

def fitsOK (d t u n d' t' u' k e : Nat) : Bool :=
  Nat.ble (d-t+1) k && (n == 0 || Nat.ble (d+1) k) &&
  (t' == 0 || Nat.ble (d'+1) k) && Nat.ble (t'+1) k &&
  (Nat.ble (t'+u'+u+n) e || Nat.ble (t'+(d-t)+2) k) &&
  (Nat.ble (t'+u'+n) e || Nat.ble (t'+d+2) k) &&
  (Nat.ble (t'+u+n) e || Nat.ble (d'+(d-t)+2) k) &&
  (Nat.ble (t'+n) e || Nat.ble (d'+d+2) k)

def windowOK (b c r s p d t u n d' t' u' : Nat) : Bool :=
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  Nat.ble (u+n) (c-s-p) && Nat.ble (t'+u') (c-s-p) &&
  fitsOK d t u n d' t' u' (b-s) (c-s-p) &&
  Nat.ble ((b-s)*(c-s-p)) (r-s-p+(u*(d-t)+n*d+(t'*d'+u'*t')))

def tick (a b c r code i : Nat) : Bool :=
  let j := step a i
  let p := step a j
  let g := step a p
  bodyOK b (mass a r i) (mass a r j) (redSize code i) (blueSize a r code i)
    (monoSize code i) (deg a b r i) &&
  windowOK b c r (mass a r g) (mass a r p) (deg a b r j) (redSize code j)
    (blueSize a r code j) (monoSize code j) (deg a b r i) (redSize code i)
    (blueSize a r code i)

def check (a b c code : Nat) : Bool :=
  Atlas.every (tick a b c (Atlas.rank a b c) code) a

theorem test_key : check 13 14 30 23356984324259158495788376895167296771719169 = true := by
  decide +kernel

#print axioms test_key
end RectangularH3.Packet.Shift
