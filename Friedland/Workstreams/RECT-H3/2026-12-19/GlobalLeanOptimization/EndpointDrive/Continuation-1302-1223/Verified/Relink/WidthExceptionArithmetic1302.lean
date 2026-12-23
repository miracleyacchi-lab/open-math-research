import WidthStableRank1225
import WidthMarginArithmetic1225
namespace RectangularH3.WidthStep
open scoped Nat

/-- Strict version of the V24 §5.4 inequality in the actual c<L regime. -/
theorem expected_four_strict1302 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c<a+b-2) :
    a*(b+c-a+2)<4*expected a b c := by
  let D:=a+b+c-2
  let r:=expected a b c
  have hD : 0<D := by dsimp[D];omega
  have hr : a*b*c≤D*r := (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hI : (b+c-a+2)*D<4*b*c := by
    apply Int.ofNat_lt.mp
    rw [show b+c-a+2=b+c+2-a by omega]
    push_cast [Nat.cast_sub (show a≤b+c+2 by omega)]
    dsimp[D]
    push_cast [Nat.cast_sub (show 2≤a+b+c by omega)]
    have hp : (0:ℤ)<(a:ℤ)-2-((c:ℤ)-b) := by omega
    have hq : (0:ℤ)<(a:ℤ)-2+((c:ℤ)-b) := by omega
    nlinarith [mul_pos hp hq]
  have hA := Nat.mul_lt_mul_of_pos_left hI (by omega : 0<a)
  have hr4 := Nat.mul_le_mul_left 4 hr
  apply Nat.lt_of_mul_lt_mul_right
  change (a*(b+c-a+2))*D<(4*r)*D
  calc
    _ = a*((b+c-a+2)*D) := by ring
    _ < a*(4*b*c) := hA
    _ = 4*(a*b*c) := by ring
    _ ≤ 4*(D*r) := hr4
    _ = _ := by ring

/-- In the strict c<L short-axis region, failure of the margin loses
exactly one degree. The low/high cardinal and edge disjointness budgets
are strict, as required by §§5.5--7. -/
theorem width_exception_inputs1302 {a b c : ℕ} (ha:4≤a) (hab:a≤b)
    (hbc:b≤c) (hc:c<a+b-2)
    (hbad : a-2 < b+c-2*(2*expected a b c/a)) :
    let r:=expected a b c
    let k:=2*r/a
    let h:=2*r%a
    let l:=a-h
    b+c-2*k=a-1 ∧ k+1≤b ∧ b+1≤2*k ∧ 2≤k ∧
    1≤l ∧ 2*l<a ∧ 2*r=a*k+h ∧
    ((2≤l → 2*k-1≤r-l ∧ k+1≤r-l) ∧
      (l=1 → 5≤a ∧ 2*k≤r-1 ∧ k+1≤r-1)) := by
  let r:=expected a b c
  let k:=2*r/a
  let h:=2*r%a
  let l:=a-h
  have hH : h<a := Nat.mod_lt _ (by omega)
  have hR : 2*r=a*k+h := (Nat.div_add_mod (2*r) a).symm
  have hr := expected_four_strict1302 ha hab hbc hc
  change a*(b+c-a+2)<4*r at hr
  change a-2<b+c-2*k at hbad
  have hX : 2*k+1≤b+c-a+2 := by omega
  have hUpper : b+c-a+2≤2*k+1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left a (show 2*k+2≤b+c-a+2 by omega)
    rw [Nat.mul_add,show a*(2*k)=2*(a*k) by ring,Nat.mul_comm a 2] at hm
    omega
  have hEq : b+c-2*k=a-1 := by omega
  have hMul : a*(b+c-a+2)=2*(a*k)+a := by
    rw [show b+c-a+2=2*k+1 by omega,Nat.mul_add,Nat.mul_one]
    ring
  have hHalf : a<2*h := by omega
  have hk : 2≤k := by omega
  have hkb : k+1≤b := by omega
  have hbK : b+1≤2*k := by omega
  have hl : 1≤l := by dsimp[l];omega
  have hl' : 2*l<a := by dsimp[l];omega
  have hlEq : a=h+l := by dsimp[l];omega
  refine ⟨hEq,hkb,hbK,hk,hl,hl',hR,?_,?_⟩
  · intro hh
    change 2≤l at hh
    change 2*k-1≤r-l ∧ k+1≤r-l
    have hm := Nat.mul_le_mul_left (a-4) hk
    have haK : a*k=(a-4)*k+4*k := by
      rw [←Nat.add_mul,show a-4+4=a by omega]
    have hS : a≤a*k+ a := by omega
    have hBound : 2*k-1≤r-l := by omega
    exact ⟨hBound,by omega⟩
  · intro hh
    change l=1 at hh
    change 5≤a ∧ 2*k≤r-1 ∧ k+1≤r-1
    have ha' : 5≤a := by
      by_contra! hn
      have ha4 : a=4 := by omega
      have hm : a*k=4*k := by rw[ha4]
      omega
    have haK : a*k=(a-4)*k+4*k := by
      rw [←Nat.add_mul,show a-4+4=a by omega]
    have hBound : 2*k≤r-1 := by omega
    exact ⟨ha',hBound,by omega⟩

#print axioms expected_four_strict1302
#print axioms width_exception_inputs1302
end RectangularH3.WidthStep
