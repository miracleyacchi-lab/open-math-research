import EarlyBalancedOwners100

/-! THIRD_GAP §3 exact count of both actual cyclic degree classes. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem third_class_counts_exact100 {a b R : Nat} (ha : 0 < a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3)) :
    thirdClassCount100 a b R 1 = a*(b+2)-2*R ∧
    thirdClassCount100 a b R 2 = 2*R-a*(b+1) ∧
    a ≤ 2*thirdClassCount100 a b R 1 ∧
    2*a ≤ 7*thirdClassCount100 a b R 2 := by
  classical
  let D := thirdDegree100 a b R
  let O := balancedOwner100 a R
  let n₁ := thirdClassCount100 a b R 1
  let n₂ := thirdClassCount100 a b R 2
  have hc : ∀ i, D i=1 ∨ D i=2 := third_degree_two_classes100 ha lo hi
  have hd (i : Fin a) : O i + O (finRotate a i) = b+D i := by
    have he := hc i
    change O i + O (finRotate a i) - b = 1 ∨ O i + O (finRotate a i) - b = 2 at he
    change O i + O (finRotate a i) = b + (O i + O (finRotate a i) - b)
    omega
  have ht : (∑ i, (O i + O (finRotate a i))) = 2*R := by
    rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate a) O]
    change (∑ i, balancedOwner100 a R i) + (∑ i, balancedOwner100 a R i) = _
    rw [balanced_owner_total100 ha]
    omega
  have hn2 : (∑ i : Fin a, if D i=2 then 1 else 0) = n₂ := by
    change _ = Fintype.card {i // D i=2}
    rw [Fintype.card_subtype (fun i => D i=2),← Finset.sum_filter]
    simp
  have hsum : (∑ i, (O i + O (finRotate a i))) = a*(b+1)+n₂ := by
    calc
      _ = ∑ i : Fin a, ((b+1) + (if D i=2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hd]
        rcases hc i with h|h <;> simp [h]
      _ = _ := by rw [Finset.sum_add_distrib,hn2]; simp
  have hpartition : n₁+n₂=a := by
    have hh : ∀ i, D i = 1 ↔ ¬ D i = 2 := fun i =>
      ⟨fun h => by simp [h],fun h => (hc i).resolve_right h⟩
    have hcard : Fintype.card {i // D i=1} = Fintype.card {i // ¬ D i=2} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hh)
    change Fintype.card {i // D i=1}+Fintype.card {i // D i=2}=a
    rw [hcard,add_comm,Fintype.card_subtype_compl,Fintype.card_fin]
    exact Nat.add_sub_of_le ((Fintype.card_subtype_le (fun i => D i = 2)).trans_eq (Fintype.card_fin a))
  rw [ht] at hsum
  have hsum' : 2*R = a*b+a+n₂ := by rw [hsum,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_add,Nat.mul_left_comm a 7] at lo
  rw [Nat.mul_add,Nat.mul_left_comm a 2] at hi
  simp only [Nat.mul_add] at *
  have h9 : a*9 = 9*a := Nat.mul_comm _ _
  have h3 : a*3 = 3*a := Nat.mul_comm _ _
  have h2 : a*2 = 2*a := Nat.mul_comm _ _
  change n₁ = a*b+a*2-2*R ∧ n₂=2*R-(a*b+a*1) ∧ a ≤ 2*n₁ ∧ 2*a ≤ 7*n₂
  omega

theorem third_class_analytic_bounds100 {a b R : Nat} (ha : 25 ≤ a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3)) :
    ∀ j, j=1 ∨ j=2 →
      8 ≤ thirdClassCount100 a b R j ∧
      thirdClassCount100 a b R j ≤ a ∧
      (a-1)/thirdClassCount100 a b R j ≤ 3 := by
  obtain ⟨_,_,h₁,h₂⟩ := third_class_counts_exact100 (by omega) lo hi
  intro j hj
  have hn : 2*a ≤ 7*thirdClassCount100 a b R j := by
    rcases hj with h|h <;> subst j <;> omega
  have h8 : 8 ≤ thirdClassCount100 a b R j := by omega
  refine ⟨h8,?_,?_⟩
  · unfold thirdClassCount100
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin a)
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega

#print axioms third_class_analytic_bounds100
#print axioms third_class_counts_exact100
end RectangularH3.EarlyTransport46
