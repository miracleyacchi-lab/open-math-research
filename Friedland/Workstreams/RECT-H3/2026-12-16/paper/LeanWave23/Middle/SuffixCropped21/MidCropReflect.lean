import MidCropArithmetic

/-! Receiver tests can be normalized in independent, small blocks
instead of reducing one monolithic atlas term. The checker reflectively
proves each block and the open theorem reconstructs the original gate. -/
namespace RectangularH3.Packet.Crop
open AllMask

def staticFree (a b c w f v q u s t : Nat) : Bool :=
  (Mono.total (Flow.val w) a == Atlas.rank a b c) && Atlas.every (Flow.ok a f v) a &&
  Atlas.every (Flow.ok a q u) a && Atlas.every (Flow.ok a s t) a &&
  Atlas.every (Free.edge f q s v) a

def step (a b c w f v q s masks : Nat) (idx : Nat → Nat) (i : Nat) : Bool :=
  let r := Atlas.rank a b c
  let M := Flow.val w
  let d := Free.D b w f
  let j := Flow.val q i
  let g := Flow.val s i
  let p := Flow.val v g
  emit b (M i) (M (Flow.val f i)) (d i) &&
    recv b c r (M g) (M p) (M j) (d j) (mask masks j)
      (idx (6*i)) (idx (6*i+1)) (idx (6*i+2))
      (M i) (d i) (mask masks i) (idx (6*i+3)) (idx (6*i+4)) (idx (6*i+5))

theorem extend {P : Nat → Bool} {k n : Nat}
    (h₁ : Atlas.every P k = true)
    (h₂ : Atlas.every (fun i => P (k+i)) n = true) :
    Atlas.every P (k+n) = true := by
  induction n with
  | zero => exact h₁
  | succ n ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h₂
    rw [Nat.add_succ,Atlas.every]
    exact Bool.and_eq_true_iff.mpr ⟨hh,ih ht⟩

theorem valid_of_split {a b c w f v q u s t masks : Nat} {idx : Nat → Nat}
    (hs : staticFree a b c w f v q u s t = true)
    (hc : Atlas.every (step a b c w f v q s masks idx) a = true) :
    testFree a b c w f v q u s t masks idx = true := by
  unfold step at hc
  simpa only [testFree,staticFree,step,Bool.and_eq_true,and_assoc] using
    (Bool.and_eq_true_iff.mpr ⟨hs,hc⟩)

#print axioms extend
#print axioms valid_of_split
end RectangularH3.Packet.Crop
