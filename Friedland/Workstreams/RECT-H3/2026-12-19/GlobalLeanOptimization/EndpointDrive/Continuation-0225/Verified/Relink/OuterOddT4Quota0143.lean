import OuterOddT4Shape2333
import ThirdShiftCapacity102
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

def recv (h x y z : ℕ) (g:Fin (A h)) : Nat := if g.val=0 then x else if g.val≤h then y else z
theorem sum_recv (h x y z : ℕ) : (∑ g:Fin (A h),recv h x y z g)=x+h*y+h*z := by
  let f : Fin (h+h+1) → Nat := recv h x y z
  change (∑ g, f g)=x+h*y+h*z
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  have h0 : f 0=x := by simp[f,recv]
  have h1 (i:Fin h) : f (Fin.castAdd h i).succ=y := by
    change (if i.val+1=0 then x else if i.val+1≤h then y else z)=y
    have hn : i.val+1 ≠ 0 := Nat.succ_ne_zero _
    have hy : i.val+1 ≤ h := Nat.succ_le_of_lt i.isLt
    rw [if_neg hn, if_pos hy]
  have h2 (i:Fin h) : f (i.addNat h).succ=z := by
    change (if i.val+h+1=0 then x else if i.val+h+1≤h then y else z)=z
    have hn : i.val+h+1 ≠ 0 := Nat.succ_ne_zero _
    have hz : ¬ i.val+h+1 ≤ h := by omega
    rw [if_neg hn, if_neg hz]
  simp [h0,h1,h2,Nat.add_assoc]

def Q (h m : ℕ) (j:Fin 2) (g:Fin (A h)) :=
  if j.val=0 then recv h h 6 (m-6) g else recv h (m+2-8*h) (m-4) 14 g

theorem qsum {h m : ℕ} (hm:4999≤m) (hh:h≤23) (j:Fin 2) :
    (∑ g,Q h m j g)=if j.val=0 then h*(m+1) else (h+1)*(m+2) := by
  fin_cases j
  · simp only [Q,if_true]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 6≤m by omega)]
    ring
  · simp only [Q,one_ne_zero,if_false]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 4≤m by omega), Nat.cast_sub (show 8*h≤m+2 by omega)]
    ring

#print axioms sum_recv
#print axioms qsum
end RectangularH3.EarlyTransport46.OuterOddT4
