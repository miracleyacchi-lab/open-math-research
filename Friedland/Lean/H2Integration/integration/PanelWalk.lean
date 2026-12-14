/-! Apply the same predicate to each label and the two corresponding rows.
Default values match Array.getElem? even beyond the ends of the arrays. -/
namespace Friedland.PanelWalk
variable {α : Type} (f : α → Nat → Nat → Bool) (fallback : α)

def run : Nat → List α → List Nat → List Nat → Bool
  | 0,_,_,_ => true
  | n+1,a,b,c =>
    f (a.head?.getD fallback) (b.head?.getD 0) (c.head?.getD 0) &&
    run n a.tail b.tail c.tail

theorem index (n : Nat) (a : List α) (b c : List Nat)
    (h : run f fallback n a b c = true) (i : Nat) (hi : i<n) :
    f (a[i]?.getD fallback) (b[i]?.getD 0) (c[i]?.getD 0) = true := by
  induction n generalizing i a b c with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [List.head?_eq_getElem?] using h.1
    | succ i =>
      have t := ih _ _ _ h.2 i (by omega)
      simpa only [List.getElem?_tail] using t

theorem arrays (n : Nat) (a : Array α) (b c : Array Nat)
    (h : run f fallback n a.toList b.toList c.toList = true) (i : Fin n) :
    f (a[i.val]?.getD fallback) (b[i.val]?.getD 0) (c[i.val]?.getD 0) = true := by
  simpa only [Array.getElem?_toList] using index f fallback n _ _ _ h i.val i.isLt

#print axioms index
#print axioms arrays
end Friedland.PanelWalk
