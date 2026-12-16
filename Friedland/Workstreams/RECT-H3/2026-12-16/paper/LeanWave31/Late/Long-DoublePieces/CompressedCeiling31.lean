import SingleGate30

/-! Extract the precise sharp integer loss from the official ceiling and
the failure of the singleton-tail chart. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open scoped Nat

theorem expected_upper31 {a b c : ℕ} (h : 2<a+b) :
    expected a b c*(L a b+c)<a*b*c+(L a b+c) := by
  have hd : 0<L a b+c := by unfold L;omega
  have he : a+b+c-2=L a b+c := by unfold L;omega
  unfold expected
  rw [he]
  by_contra hn
  have hx : 0<(a*b*c ⌈/⌉ (L a b+c)) := by
    by_contra e
    rw [Nat.eq_zero_of_not_pos e,Nat.zero_mul] at hn
    omega
  have hl : a*b*c ⌈/⌉ (L a b+c)≤(a*b*c ⌈/⌉ (L a b+c))-1 := by
    apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [Nat.mul_comm (L a b+c),Nat.sub_mul,Nat.one_mul]
    omega
  omega

theorem tail_slack31 {a b q t r s : ℕ} (hab : a≤b) (hq : 4≤q) (hqa : q≤a)
    (ht : 3*t=q+1) (hcost : 3*(a*b)+s=3*r+q*L a b)
    (hbad : ¬tailCost a b q≤r) : L a b+s<3*t*(t-1) := by
  let x := a-t
  let y := b-t
  have hx : t+x=a := Nat.add_sub_of_le (by omega)
  have hy : t+y=b := Nat.add_sub_of_le (by omega)
  have hkey : 3*(t+x*y)+3*t*L a b = 3*(a*b)+3*t*(t-1) := by
    have eq : L a b=2*(t-1)+x+y := by unfold L; omega
    rw [eq,←hx,←hy]
    have e : t=(t-1)+1 := by omega
    generalize t-1=w at *
    rw [e]
    ring
  have eq : 3*t*L a b=q*L a b+L a b := by rw [ht,Nat.add_mul,Nat.one_mul]
  have ht' : (q+1)/3=t := by omega
  unfold tailCost at hbad
  rw [ht'] at hbad
  change ¬t+x*y≤r at hbad
  omega

theorem sharp_data31 {a b c r q : ℕ} (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 4≤q) (hqa : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hbad : ¬Ready30 a b c q r) :
    ∃ s t, c%3=1 ∧ 3*a<4*q ∧ q+1=3*t ∧ s≤4 ∧ 3*r=c*q+1 ∧
      3*a*b+s=q*(L a b+c)+1 ∧ L a b+s<3*t*(t-1) := by
  let s := 3*r+q*L a b-3*(a*b)
  let t := (q+1)/3
  unfold Ready30 Ready29 at hbad
  have he : 3*r=c*q+1 := by omega
  have hq3 : 3*t=q+1 := by unfold t; omega
  have hs : 3*(a*b)+s=3*r+q*L a b := Nat.add_sub_of_le hcost
  have hceil : r*(L a b+c)<a*b*c+(L a b+c) := by
    rw [hr]
    exact expected_upper31 (by omega : 2<a+b)
  have e : 3*(r*(L a b+c))=3*(a*b*c)+L a b+c*s := by
    calc
      _ = (3*r)*L a b+3*r*c := by ring
      _ = (c*q+1)*L a b+3*r*c := by rw [he]
      _ = (3*r+q*L a b)*c+L a b := by ring
      _ = _ := by rw [←hs]; ring
  have hs4 : s≤4 := by
    by_contra h
    have hx := Nat.mul_le_mul_left c (show 5≤s by omega)
    omega
  refine ⟨s,t,by omega,by omega,hq3.symm,hs4,he,?_,tail_slack31 hab hq hqa hq3 hs (by omega)⟩
  rw [Nat.mul_assoc 3 a b,hs,he]
  ring

#print axioms expected_upper31
#print axioms sharp_data31
end RectangularH3.ShortPencil.Steiner.Directed
