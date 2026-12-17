import EarlyBalancedClassCounts100

/-! Physical label budgets of the two actual owner classes. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def thirdClassLabels100 (a b R j : Nat) : Nat :=
  ∑ i : {i : Fin a // thirdDegree100 a b R i = j}, balancedOwner100 a R i.val

theorem third_class_label_bounds100 {a b R m : Nat} (ha : 0 < a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3))
    (hlo : ∀ i, m ≤ balancedOwner100 a R i)
    (hhi : ∀ i, balancedOwner100 a R i ≤ m+2) :
    a*m ≤ 2*thirdClassLabels100 a b R 1 ∧
    2*a*m ≤ 7*thirdClassLabels100 a b R 2 ∧
    2*(thirdClassLabels100 a b R 1+2*thirdClassLabels100 a b R 2) ≤ 3*a*(m+2) := by
  obtain ⟨he1,he2,hn1,hn2⟩ := third_class_counts_exact100 ha lo hi
  obtain ⟨h0,h1,_⟩ := third_rank_scaled_window100 ha lo hi
  let A := thirdClassCount100 a b R 1
  let B := thirdClassCount100 a b R 2
  have hAB : A+B=a := by
    change thirdClassCount100 a b R 1 + thirdClassCount100 a b R 2 = a
    rw [he1,he2]
    simp only [Nat.mul_add,Nat.mul_one] at *
    have h2 : a*2=2*a := Nat.mul_comm _ _
    omega
  have hb : 2*(A+2*B) ≤ 3*a := by change a ≤ 2*A at hn1; omega
  have bound (j : Nat) : m*thirdClassCount100 a b R j ≤ thirdClassLabels100 a b R j ∧
      thirdClassLabels100 a b R j ≤ (m+2)*thirdClassCount100 a b R j := by
    unfold thirdClassCount100 thirdClassLabels100
    refine ⟨?_,?_⟩
    · rw [Nat.mul_comm]
      calc
        _ = ∑ _ : {i : Fin a // thirdDegree100 a b R i = j}, m := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hlo i.val)
    · rw [Nat.mul_comm]
      calc
        _ ≤ ∑ _ : {i : Fin a // thirdDegree100 a b R i = j}, (m+2) :=
          Finset.sum_le_sum (fun i _ => hhi i.val)
        _ = _ := by simp
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ m*(2*A) := by rw [Nat.mul_comm a m]; exact Nat.mul_le_mul_left m hn1
      _ = 2*(m*A) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (bound 1).1
  · calc
      _ ≤ m*(7*B) := by rw [Nat.mul_comm (2*a) m]; exact Nat.mul_le_mul_left m hn2
      _ = 7*(m*B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 7 (bound 2).1
  · calc
      _ ≤ 2*((m+2)*A+2*((m+2)*B)) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add (bound 1).2 (Nat.mul_le_mul_left 2 (bound 2).2))
      _ = (2*(A+2*B))*(m+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (m+2) hb

#print axioms third_class_label_bounds100
end RectangularH3.EarlyTransport46
