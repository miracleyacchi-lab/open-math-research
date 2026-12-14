import PanelWalk

/-! Consecutive segments of the three input streams. At the join the second
proof starts exactly where the first stops, even if a stream is exhausted. -/
namespace Friedland.PanelWalk
variable {α : Type} {f : α → Nat → Nat → Bool} {fallback : α}

theorem followed (k m : Nat) (a : List α) (b c : List Nat)
    (h : run f fallback k a b c = true)
    (t : run f fallback m (a.drop k) (b.drop k) (c.drop k) = true) :
    run f fallback (k+m) a b c = true := by
  induction k generalizing a b c with
  | zero => simpa only [List.drop_zero, Nat.zero_add] using t
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    rw [Nat.succ_add, run, Bool.and_eq_true]
    refine ⟨h.1, ih a.tail b.tail c.tail h.2 ?_⟩
    simpa only [List.drop_tail] using t

def segment (g : α → Nat → Nat → Bool) (d : α) (a : Array α)
    (b c : Array Nat) (s k : Nat) : Bool :=
  run g d k (a.toList.drop s) (b.toList.drop s) (c.toList.drop s)

theorem adjacent {a : Array α} {b c : Array Nat} (s k m : Nat)
    (left : segment f fallback a b c s k = true)
    (right : segment f fallback a b c (s+k) m = true) :
    segment f fallback a b c s (k+m) = true := by
  unfold segment at *
  refine followed k m _ _ _ left ?_
  simpa only [List.drop_drop] using right

theorem start {a : Array α} {b c : Array Nat} {n : Nat}
    (h : segment f fallback a b c 0 n = true) :
    run f fallback n a.toList b.toList c.toList = true := by
  simpa only [segment, List.drop_zero] using h

#print axioms followed
#print axioms adjacent
#print axioms start
end Friedland.PanelWalk
