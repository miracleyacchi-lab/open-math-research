import ThirdAllocationArithmeticBridgeNext
import Mathlib.Tactic.SplitIfs
namespace RectangularH3.EarlyTransport46.OddShortTail2159
abbrev Ix (h e : ℕ) := Fin (h*4+e)
def dest (h e i : ℕ) : ℕ :=
  if i=h*4-4 then h*4 else
  if i=h*4+e-1 then h*4-1 else
  if h*4-1≤i then (if i=h*4+e-2 then h*4-2 else i+2) else
  if i%4=0 then i+3 else i-1
def src (h e g : ℕ) : ℕ :=
  if g=h*4 then h*4-4 else
  if g=h*4-1 then h*4+e-1 else
  if g=h*4-2 then h*4+e-2 else
  if h*4<g then g-2 else
  if g%4=3 then g-3 else g+1
private theorem dest_lt {h e i : ℕ} (hh : 2≤h) (he : 1≤e) (hi : i<h*4+e) : dest h e i<h*4+e := by
  unfold dest
  split_ifs <;> omega
private theorem src_lt {h e i : ℕ} (hh : 2≤h) (he : 1≤e) (hi : i<h*4+e) : src h e i<h*4+e := by
  unfold src
  split_ifs <;> omega
private theorem src_dest {h e i : ℕ} (hh : 2≤h) (he : 1≤e) (hi : i<h*4+e) : src h e (dest h e i)=i := by
  unfold dest
  split_ifs <;> unfold src <;> split_ifs <;> omega
private theorem dest_src {h e g : ℕ} (hh : 2≤h) (he : 1≤e) (hg : g<h*4+e) : dest h e (src h e g)=g := by
  unfold src
  split_ifs <;> unfold dest <;> split_ifs <;> omega

def primary (h e : ℕ) (hh : 2≤h) (he : 1≤e) : Ix h e ≃ Ix h e where
  toFun i := ⟨dest h e i.val,dest_lt hh he i.isLt⟩
  invFun g := ⟨src h e g.val,src_lt hh he g.isLt⟩
  left_inv i := Fin.ext (src_dest hh he i.isLt)
  right_inv g := Fin.ext (dest_src hh he g.isLt)

theorem primary_legal {h e : ℕ} (hh : 2≤h) (he : 1≤e) (i : Ix h e) :
    i≠primary h e hh he i ∧ finRotate (h*4+e) i≠primary h e hh he i := by
  have hi := i.isLt
  constructor
  · intro eq
    have hv : i.val=dest h e i.val := congrArg Fin.val eq
    unfold dest at hv
    split_ifs at hv <;> omega
  · intro eq
    have hv : (finRotate (h*4+e) i).val=dest h e i.val := congrArg Fin.val eq
    rw [allocRotateValue_next (by omega : 3≤h*4+e)] at hv
    by_cases hx : i.val+1<h*4+e
    · rw [Nat.mod_eq_of_lt hx] at hv
      unfold dest at hv
      split_ifs at hv <;> omega
    · rw [show i.val+1=h*4+e by omega,Nat.mod_self] at hv
      unfold dest at hv
      split_ifs at hv <;> omega
#print axioms primary_legal
end RectangularH3.EarlyTransport46.OddShortTail2159
