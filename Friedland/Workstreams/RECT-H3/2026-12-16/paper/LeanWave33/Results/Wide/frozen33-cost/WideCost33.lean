import MidSpareCritical

/-! Exact integral block prices, including a possible zero charge.
There is no fixed list of widths or congruence conditions. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
open scoped Nat
variable {a b c R t u p : ℕ}

def price (a c R u : ℕ) := (u*(c+u)) ⌈/⌉ (R-c+(a-1)*u)

theorem price_le (hc : c<R) :
    price a c R u ≤ t ↔ u*(c+u) ≤ (R-c+(a-1)*u)*t :=
  _root_.ceilDiv_le_iff_le_mul (by omega : 0<R-c+(a-1)*u)

theorem zero_price (a : ℕ) (hc : c<R) : price a c R 0=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [price_le hc,Nat.zero_mul,Nat.mul_zero]

theorem price_empty (hc : c<R) (h : price a c R u≤0) : u=0 := by
  rw [price_le hc,Nat.mul_zero] at h
  by_contra! hu
  have := Nat.mul_pos (show 0<u by omega) (show 0<c+u by omega)
  omega

/-- The price is exactly the minimal width for this charge and
decomposition, not a rounded upper bound. -/
theorem price_iff (hc : c<R) (hp : p+u=(a-1)*t) :
    price a c R u≤t ↔ (t+u)*c≤t*R+u*p := by
  have h : (R-c+(a-1)*u)*t+t*c = t*R+u*p+u*u := by
    calc
      _ = t*(R-c+c)+u*((a-1)*t) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hc.le,←hp];ring
  rw [price_le hc,Nat.mul_add,Nat.add_mul t u c]
  omega

theorem charge_affordable (hc : c<R) (hu : u+2≤a)
    (h : price a c R u≤t) : u≤(a-1)*t := by
  by_cases ht : t=0
  · subst t
    rw [price_empty hc h]
    omega
  · exact (show u≤a-1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem matrix_affordable (ht : 0<t) (hu : u+2≤a)
    (hp : p+u=(a-1)*t) : 1+(a-1)*(t-1)≤p ∧ t+u+p=a*t := by
  have hx : (a-1)*(t-1)+(a-1)=(a-1)*t := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ht]
  have hy : (a-1)*t+t=a*t := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

theorem layer_owners (H : Strict a b c) :
    a-2 ≤ deficit a b c-b ∧
    expected a b c + (deficit a b c-b)=(a-1)*b := by
  have ha := H.first
  obtain ⟨_,hr,_,hx⟩ := ceiling_bounds H
  have hsum : deficit a b c + expected a b c=a*b := by unfold deficit;omega
  have hu := Packet.Multi.upper_room H
  unfold L at hu
  have hy : (a+b+c-2)*expected a b c + (a+b+c-2)*deficit a b c =
      a*b*c+(a+b-2)*(a*b) := by
    rw [←Nat.mul_add,Nat.add_comm (expected a b c),hsum,show a+b+c-2=a+b-2+c by omega]
    ring
  have hl : a+b-2≤deficit a b c := by
    by_contra! h
    have hmul : (a+b+c-2)*(deficit a b c+1)≤(a+b-2)*(a*b) := by
      rw [Nat.mul_comm (a+b+c-2)]
      exact Nat.mul_le_mul h (by omega)
    rw [Nat.mul_succ] at hmul
    omega
  have hr' : (a-1)*b+b=a*b := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

#print axioms price_iff
#print axioms charge_affordable
#print axioms matrix_affordable
#print axioms layer_owners
end RectangularH3.Wide29
