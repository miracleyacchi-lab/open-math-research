import MidAllMaskClipArithmetic

namespace RectangularH3.Packet.Crop
open AllMask Rotor Shift

def prefixOK (m d q o : Nat) (s : Bool) : Bool :=
  Nat.ble o m && Atlas.every (fun i => bit q i != s) (min o d)

def load (m d q A U V z : Nat) (s : Bool) : Nat :=
  let i := digit V z
  if Nat.blt i m && digit U i == z then width d q (i+A) s+1 else 0

def leftCredit (k m d q A U V M D Q B u v i : Nat) : Nat :=
  let z := digit U i
  Clip.roomL k (load m d q A U V z false) (load M D Q B u v z true) - 1

def rightCredit (k m d q A U V M D Q B u v i : Nat) : Nat :=
  let z := digit u i
  Clip.roomR k (load m d q A U V z false) (load M D Q B u v z true) - 1

def recv (b c r s p m d q A U V M D Q B u v : Nat) : Bool :=
  let k := b-s
  let e := c-s-p
  let n := m-A
  let N := M-B
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  Nat.ble 2 k && prefixOK m d q A false && prefixOK M D Q B true &&
  valid n e U V && valid N e u v &&
  Nat.ble (k*e) (r-s-p + (Mono.total (leftCredit k n d q A U V N D Q B u v) n +
    Mono.total (rightCredit k n d q A U V N D Q B u v) N))

def test (a b c f q s masks : Nat) (idx : Nat → Nat) : Bool :=
  let r := Atlas.rank a b c
  let M := mass a r
  let d := Rotor.degree a b r f
  let i₀ := (s+a-f)%a
  Rotor.legal a f q i₀ s && Atlas.every (fun i =>
    let j := shift a q i
    let g := shift a s i
    let p := shift a i₀ i
    emit b (M i) (M (shift a f i)) (d i) &&
      recv b c r (M g) (M p) (M j) (d j) (mask masks j)
        (idx (6*i)) (idx (6*i+1)) (idx (6*i+2))
        (M i) (d i) (mask masks i) (idx (6*i+3)) (idx (6*i+4)) (idx (6*i+5))) a

end RectangularH3.Packet.Crop

namespace RectangularH3.Packet.Crop
open AllMask

/-! Bases and assignment maps need not be balanced or cyclic. -/
def testFree (a b c w f v q u s t masks : Nat) (idx : Nat → Nat) : Bool :=
  let r := Atlas.rank a b c
  let M := Flow.val w
  let d := Free.D b w f
  (Mono.total M a == r) && Atlas.every (Flow.ok a f v) a &&
  Atlas.every (Flow.ok a q u) a && Atlas.every (Flow.ok a s t) a &&
  Atlas.every (Free.edge f q s v) a &&
  Atlas.every (fun i =>
    let j := Flow.val q i
    let g := Flow.val s i
    let p := Flow.val v g
    emit b (M i) (M (Flow.val f i)) (d i) &&
    recv b c r (M g) (M p) (M j) (d j) (mask masks j)
      (idx (6*i)) (idx (6*i+1)) (idx (6*i+2))
      (M i) (d i) (mask masks i) (idx (6*i+3)) (idx (6*i+4)) (idx (6*i+5))) a

end RectangularH3.Packet.Crop
