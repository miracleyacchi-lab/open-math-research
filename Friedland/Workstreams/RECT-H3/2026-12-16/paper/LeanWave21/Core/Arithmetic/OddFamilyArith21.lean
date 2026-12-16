import OddBudgetArith21

namespace RectangularH3.ShortPencil.Wide
open scoped Nat

def oddFamilyA (m : ℕ) : ℕ := 3*m+3
def oddFamilyN (m : ℕ) : ℕ := 3*(m*m)+3*m

theorem odd_family_rank {m : ℕ} (hm : 1≤m) :
    expected (oddFamilyA m) (oddFamilyA m) (2*oddFamilyN m+1) = 3*oddFamilyN m+3 := by
  let a := oddFamilyA m
  let n := oddFamilyN m
  let c := 2*n+1
  let d := 6*(m*m)+12*m+5
  let r := 3*n+3
  have hd : a+a+c-2=d := by
    dsimp [a,c,n,d,oddFamilyA,oddFamilyN]
    have e : 2*(3*(m*m)+3*m)=6*(m*m)+6*m := by ring
    omega
  have eqn : a*a*c+(9*m+6)=d*r := by
    dsimp [a,c,n,d,r,oddFamilyA,oddFamilyN]
    ring
  have hdp : 0<d := by dsimp [d];omega
  have hmsq : 1≤m*m := Nat.mul_le_mul hm hm
  have hrem : 9*m+6<d := by dsimp [d];omega
  change expected a a c = r
  rw [expected,hd]
  apply le_antisymm
  · exact (ceilDiv_le_iff_le_mul hdp).mpr (by omega)
  · by_contra! H
    have Hm := Nat.mul_le_mul_left d (show (a*a*c ⌈/⌉ d)+1≤r by omega)
    rw [Nat.mul_add,mul_one] at Hm
    have Hc := (ceilDiv_le_iff_le_mul hdp).mp (le_refl (a*a*c ⌈/⌉ d))
    omega

theorem odd_family_budget {m : ℕ} (hm : 1≤m) :
    let a := oddFamilyA m
    let n := oddFamilyN m
    Strict a a (2*n+1) ∧ OddBudget a a n (expected a a (2*n+1)) := by
  intro a n
  have ha : a=3*m+3 := rfl
  have hn : n=3*(m*m)+3*m := rfl
  have hL : L a a=6*m+4 := by unfold L;omega
  have ha1 : a-1=3*m+2 := by omega
  have ha3 : a-3=3*m := by omega
  have hN : 0<n := by omega
  have hupper : (a-1)*(a-1)=9*(m*m)+12*m+4 := by rw [ha1];ring
  constructor
  · exact ⟨by omega,le_rfl,by omega,by unfold Upper;omega⟩
  rw [odd_family_rank hm]
  apply odd_budget_optimal.mpr
  refine ⟨hN,le_rfl,3,3,le_rfl,by omega,by omega,?_,?_,?_⟩
  · change 2*(a*a) ≤ 2*(3*n+3)+3*L a a
    apply le_of_eq
    rw [hL,hn,ha]
    ring
  · change n*3+3 ≤ 3*n+3
    rw [Nat.mul_comm n 3]
  · rw [ha3, Nat.add_sub_cancel]
    calc
      (3*m)*(3*m) = 9*(m*m) := by ring
      _ ≤ 9*(m*m)+9*m := Nat.le_add_right _ _
      _ = 3*n := by rw [hn];ring

#print axioms odd_family_rank
#print axioms odd_family_budget
end RectangularH3.ShortPencil.Wide
