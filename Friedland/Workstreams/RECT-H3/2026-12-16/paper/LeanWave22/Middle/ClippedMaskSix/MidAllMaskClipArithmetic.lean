import MidAllMaskArithmetic
import MidClipTest

/-! Two arbitrary masks of one full cyclic donor each, with
arbitrary injective slot maps. Clipping reserves every evaluation
row, and the credit is calculated after its reservation. -/
namespace RectangularH3.Packet.AllMaskClip
open AllMask Shift Rotor

def leftCredit (k m d q U V M D Q u v i : Nat) : Nat :=
  let z := digit U i
  Clip.roomL k (load m d q U V z false) (load M D Q u v z true) - 1

def rightCredit (k m d q U V M D Q u v i : Nat) : Nat :=
  let z := digit u i
  Clip.roomR k (load m d q U V z false) (load M D Q u v z true) - 1

def recv (b c r s p m d q U V M D Q u v : Nat) : Bool :=
  let k := b-s
  let e := c-s-p
  Nat.ble b (s+p) && Nat.ble s b && Nat.ble (s+p) c && Nat.ble (s+p) r &&
  Nat.ble 2 k && valid m e U V && valid M e u v &&
  Nat.ble (k*e) (r-s-p + (Mono.total (leftCredit k m d q U V M D Q u v) m +
    Mono.total (rightCredit k m d q U V M D Q u v) M))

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
        (idx (4*i)) (idx (4*i+1))
        (M i) (d i) (mask masks i) (idx (4*i+2)) (idx (4*i+3))) a

end RectangularH3.Packet.AllMaskClip

namespace RectangularH3.Packet.AllMaskClip
open AllMask

/-! Unlike test, no balancing or translation condition is imposed. -/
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
      (idx (4*i)) (idx (4*i+1))
      (M i) (d i) (mask masks i) (idx (4*i+2)) (idx (4*i+3))) a

end RectangularH3.Packet.AllMaskClip
