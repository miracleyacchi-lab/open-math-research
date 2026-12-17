import ThirdFourActualDelivery102
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def thirdFourOwner102 (a b : Nat) (g : Fin a) : Nat :=
  thirdFourM102 b+thirdFourBit102 a (thirdFourH102 a b) g.val

def thirdFourShift102 {a : Nat} (g : Fin a) (j : Nat) : Fin a :=
  ⟨(g.val+j)%a,Nat.mod_lt _ g.pos⟩

theorem third_four_bit_mod102 {a : Nat} (ha : 0<a) (h i : Nat) :
    thirdFourBit102 a h (i%a)=thirdFourBit102 a h i := by
  have hrep (x k : Nat) :
      thirdFourBit102 a h (x+k*a)=thirdFourBit102 a h x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,third_four_bit_period102 ha,ih]
  have hi : i%a+(i/a)*a=i := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div i a
  rw [←hrep (i%a) (i/a),hi]

theorem third_four_owner_total102 {a b : Nat} (ha : 0<a) :
    (∑ g,thirdFourOwner102 a b g)=thirdFourRank101 a b := by
  let m := thirdFourM102 b
  let h := thirdFourH102 a b
  have huu : (∑ g : Fin a, thirdFourBit102 a h g.val)=h := by
    rw [Fin.sum_univ_eq_sum_range (thirdFourBit102 a h) a]
    unfold thirdFourBit102
    rw [Finset.sum_range_tsub (f:=fun i => i*h/a)
      (fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) a]
    simp only [Nat.zero_mul,Nat.zero_div,Nat.sub_zero]
    rw [Nat.mul_comm,Nat.mul_div_cancel _ ha]
  rw [third_four_rank_split102]
  change (∑ g : Fin a,(m+thirdFourBit102 a h g.val))=a*m+h
  rw [Finset.sum_add_distrib,huu]
  simp

/-- Signed budgets on the actual finite owner roster, with wrapping at the
original first-axis cardinality and the true critical rank on the four gate. -/
theorem third_four_finite_delivery102 {a b : Nat} (ha : 4≤a) (hb : 17≤b)
    (hfour : thirdCritical101 a b=thirdFourRank101 a b) (i : Fin a) :
    let m := thirdFourM102 b
    let M (j : Nat) : ℤ := thirdFourOwner102 a b (thirdFourShift102 i j)
    let K := (b : ℤ)-M 3
    let e := (a : ℤ)+b+1-(M 2+M 3)
    let d := M 0+M 1-(b : ℤ)
    let X := K*e-((thirdCritical101 a b : ℤ)-M 2-M 3)
    (a : ℤ)-1≤e ∧ 3≤e ∧ 1≤d ∧ d≤2 ∧ d≤K-1 ∧
      K<M 0 ∧ d-1≤M 0-K ∧ X≤m*d ∧ max 0 X≤M 0*d := by
  have H := third_four_actual_delivery102 ha hb i.val
  simp only [thirdFourOwner102,thirdFourShift102,third_four_bit_mod102 i.pos,hfour,Nat.cast_add,Nat.add_zero]
  exact H

#print axioms third_four_bit_mod102
#print axioms third_four_owner_total102
#print axioms third_four_finite_delivery102
end RectangularH3.EarlyTransport46
