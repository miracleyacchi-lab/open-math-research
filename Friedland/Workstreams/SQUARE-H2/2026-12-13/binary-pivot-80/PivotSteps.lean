import Selected
import Mathlib.Tactic.Eval
namespace Friedland.Binary.PivotSteps
abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 4096
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 12,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 12,used)

def pass (w mask n : ℕ) (z : State) : Bool := sweep w mask n z.1 z.2.1 z.2.2

theorem append (w mask n m : ℕ) (z t : State)
    (h : advance w mask n z=some t) (ht : pass w mask m t=true) :
    pass w mask (n+m) z=true := by
  induction n generalizing z with
  | zero =>
    simp only [advance,Option.some.injEq] at h
    rw [zero_add,h]
    exact ht
  | succ n ih =>
    obtain ⟨x,op,u⟩ := z
    simp only [Nat.succ_add,pass,sweep]
    rw [advance] at h
    by_cases hj : op % 4096 < w
    · simp only [hj,↓reduceIte] at h ⊢
      split at h
      next hp =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨hp,ih _ h⟩
      next => contradiction
    · simp only [hj,↓reduceIte] at h ⊢
      exact ih _ h

def start (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : State :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  (groupRows w len g k 0 &&& (mask * keep w q),op,q)

theorem select (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hs : s≤r ∧ 0<r*(a+(b+c)))
    (h : pass (a*(b*c)) (geometric (a*(b*c)) (k*len)) (k*len)
      (start a b c r P s t k cols len op)=true) :
    selected a b c r P s t k cols len op=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs,h⟩

end Friedland.Binary.PivotSteps
