import Init
namespace Across
def entry (r k:Nat) := ((r >>> (10*k)) % 1024) % 1009

def run (a b c : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | 0,_,_,_ => true
  | n+1,x,y,z =>
    ((entry (x.head?.getD 0) a + entry (y.head?.getD 0) b) % 1009 ==
      entry (z.head?.getD 0) c) && run a b c n x.tail y.tail z.tail

theorem walk (a b c n : Nat) (x y z : List Nat)
    (h : run a b c n x y z = true) (i : Nat) (hi : i<n) :
    (entry (x[i]?.getD 0) a + entry (y[i]?.getD 0) b)%1009 =
      entry (z[i]?.getD 0) c := by
  induction n generalizing x y z i with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    cases i with
    | zero =>
      simpa only [List.head?_eq_getElem?] using eq_of_beq h.1
    | succ i =>
      simpa only [List.getElem?_tail] using ih _ _ _ h.2 i (by omega)

theorem array_walk (a b c n : Nat) (x y z : Array Nat)
    (h : run a b c n x.toList y.toList z.toList = true) (i : Fin n) :
    (entry (x[i.val]?.getD 0) a + entry (y[i.val]?.getD 0) b)%1009 =
      entry (z[i.val]?.getD 0) c := by
  simpa only [Array.getElem?_toList] using walk _ _ _ _ _ _ _ h i.val i.isLt
end Across
