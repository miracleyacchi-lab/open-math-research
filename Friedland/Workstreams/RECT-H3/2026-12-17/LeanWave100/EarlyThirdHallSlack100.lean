import EarlyThirdRoundedBounds100

/-! THIRD_GAP §3: enough slack for actual residue-tree/Hall constraints (1),
with fixed honest bounds on sender and receiver maxima. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem analytic_class_hall100 {a n m P : ℕ}
    (S : Fin n → ℕ) (Q : Fin a → ℕ)
    (hm : 348 ≤ m) (hn : 8 ≤ n) (hratio : 2*a ≤ 7*n) (hP : P ≤ 3)
    (hS : ∀ i, m ≤ S i)
    (hbalance : (∑ i, S i) = ∑ g, Q g) :
    (∀ i, ((a-1)/n+2)*(2*P-1) ≤ S i) ∧
    (a+n-1)*(2*P-1)+((m+2)+2*(5*m/2)) ≤ ∑ g, Q g ∧
    (a+n-1)*(2*P-1)+(2*(m+2)+(5*m/2)) ≤ ∑ g, Q g := by
  have hn0 : 0 < n := by omega
  have hdiv : (a-1)/n < 4 := (Nat.div_lt_iff_lt_mul hn0).mpr (by omega)
  have hp : 2*P-1 ≤ 5 := by omega
  have hshape : (a-1)/n+2 ≤ 5 := by omega
  have hlocal : ((a-1)/n+2)*(2*P-1) ≤ 25 :=
    Nat.mul_le_mul hshape hp
  have hcost : (a+n-1)*(2*P-1) ≤ n*23 := calc
    _ ≤ (a+n-1)*5 := Nat.mul_le_mul_left _ hp
    _ ≤ _ := by omega
  have hstack : n*23+n*(m-23)=n*m := by
    rw [← Nat.mul_add,show 23+(m-23)=m by omega]
  have hrest := Nat.mul_le_mul_right (m-23) hn
  have htotal : n*m ≤ ∑ g, Q g := by
    rw [← hbalance]
    calc
      _ = ∑ _i : Fin n, m := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hS i
  refine ⟨fun i => hlocal.trans ((by omega : 25 ≤ m).trans (hS i)), ?_, ?_⟩ <;> omega

#print axioms analytic_class_hall100
end RectangularH3.EarlyTransport46
