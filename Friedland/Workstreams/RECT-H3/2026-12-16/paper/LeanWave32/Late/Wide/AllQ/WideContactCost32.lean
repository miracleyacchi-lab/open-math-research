import MidSpareCritical

/-! Exact contact arithmetic with an arbitrary residual width.
The deficit layer here is n=E−b, not E itself. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c q p D d n : ℕ}

def slack32 (a b c : ℕ) : ℕ := (a+b+c-2)*expected a b c-a*b*c

theorem pay_remainder (H : Strict a b c) (hp : D+p=q*a)
    (hr : q*expected a b c=p*b+d) (hs : d*(a-2+c)≤q*slack32 a b c) :
    D*c≤p*(a-2)+q*expected a b c := by
  have ha := H.first
  have hab := H.ordered₁
  let R := expected a b c
  let S := a+b+c-2
  have hx : q*(S*R)=p*(a-2)*b+p*b*c+d*(a-2+c)+q*R*b := by
    calc
      _ = q*R*(a-2+c)+q*R*b := by rw [show S=a-2+c+b by unfold S; omega]; ring
      _ = (p*b+d)*(a-2+c)+q*R*b := by rw [←hr]
      _ = _ := by ring
  have hy : q*(a*b*c)=D*c*b+p*b*c := by
    calc
      _ = q*a*(b*c) := by ring
      _ = _ := by rw [←hp]; ring
  have hv : q*(a*b*c)≤q*(S*R) := Nat.mul_le_mul_left _ (ceiling_bounds H).2.2.1
  change d*(a-2+c)≤q*(S*R-a*b*c) at hs
  rw [Nat.mul_sub,hx,hy] at hs
  rw [hx,hy] at hv
  apply Nat.le_of_mul_le_mul_right _ (show 0<b by omega)
  change D*c*b≤(p*(a-2)+q*R)*b
  rw [Nat.add_mul]
  omega

theorem split_owners (H : Strict a b c) (hp : q+1+p=q*a)
    (he : deficit a b c=b+n) (hb : b=q*n+d) :
    expected a b c=p*n+(a-1)*d ∧ q*expected a b c=p*b+d := by
  have ha := H.first
  have hu := (ceiling_bounds H).2.1
  have hsum : deficit a b c + expected a b c = a*b := by unfold deficit; omega
  have hprod : a*d=(a-1)*d+d := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤a by omega)]
  have hx : b+n+(p*n+(a-1)*d)=a*b := by
    rw [hb,Nat.mul_add a,←Nat.mul_assoc a q,Nat.mul_comm a q,←hp,hprod]
    ring
  have hr : expected a b c=p*n+(a-1)*d := by omega
  refine ⟨hr,?_⟩
  have hQ : q*(a-1)=p+1 := by rw [Nat.mul_sub,Nat.mul_one]; omega
  rw [hr,hb,Nat.mul_add,←Nat.mul_assoc q (a-1) d,hQ]
  ring

#print axioms pay_remainder
#print axioms split_owners
end RectangularH3.Wide29
