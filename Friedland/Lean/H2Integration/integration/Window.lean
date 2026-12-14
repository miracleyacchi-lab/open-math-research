import NumericRows

/-! Compose independent row intervals. All intervals refer to the same
two arrays. Splitting does not remove or duplicate a matrix equation. -/
namespace Friedland.Word.Numeric

def window (n:Nat) (a x:Array Nat) (start len:Nat) :=
  scan (fun i => test n a x (start+i)) len

theorem merge (n:Nat) (a x:Array Nat) (start len:Nat)
    (first:scan (test n a x) start=true)
    (next:window n a x start len=true) : scan (test n a x) (start+len)=true := by
  induction len with
  | zero => exact first
  | succ k ih =>
    change scan (fun i => test n a x (start+i)) (k+1)=true at next
    rw [scan,Bool.and_eq_true] at next
    rw [Nat.add_succ,scan,Bool.and_eq_true]
    exact ⟨ih next.1,next.2⟩

theorem join (n:Nat) (a x:Array Nat) (start r s:Nat)
    (left:window n a x start r=true)
    (right:window n a x (start+r) s=true) :
    window n a x start (r+s)=true := by
  induction s with
  | zero => exact left
  | succ k ih =>
    unfold window at right ⊢
    rw [scan,Bool.and_eq_true] at right
    rw [Nat.add_succ,scan,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨ih right.1,right.2⟩

theorem cover (n:Nat) (a x:Array Nat)
    (all:window n a x 0 n=true) : check n a x=true := by
  simpa only [Nat.zero_add,check] using merge n a x 0 n rfl all

#print axioms merge
#print axioms join
#print axioms cover
end Friedland.Word.Numeric
