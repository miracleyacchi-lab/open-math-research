import SecondReserveContact92

/-! The diagonal derivative on the monic coefficient chart is onto:
the velocity never changes the leading coefficient or adds high terms. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

/-- The two factor variations independently detect every retained node. -/
theorem contact_monic_onto92 (S T R : Finset K) (hST : Disjoint S T) (hR : R⊆S∪T)
    (rhs : ↥R → K) :
    ∃ du dv : K[X],
      (∀ k ≥ S.card, du.coeff k = 0) ∧ (∀ k ≥ T.card, dv.coeff k = 0) ∧
      ∀ t : ↥R, contactValue92 S T du dv t = rhs t := by
  let b (u : ↥R) := contactVariation92 S T (u : K)
  let c (u : ↥R) := rhs u / contactValue92 S T (b u).1 (b u).2 u.val
  have hzero (Q : Finset K) (u : K) (hu : u∈Q) (k : Nat) (hk : Q.card≤k) :
      (nodesPoly (Q.erase u)).coeff k = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    refine (nodes_degree91 _).trans_lt ?_
    rw [Finset.card_erase_of_mem hu]
    have hh : 0<Q.card := Finset.card_pos.mpr ⟨u,hu⟩
    omega
  refine ⟨∑ u, C (c u) * (b u).1,∑ u, C (c u) * (b u).2,?_,?_,?_⟩
  · intro k hk
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro u _
    rw [coeff_C_mul]
    by_cases h : (u : K)∈S
    · simp [b,contactVariation92,h,hzero S u h k hk]
    · simp [b,contactVariation92,h]
  · intro k hk
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro u _
    rw [coeff_C_mul]
    by_cases h : (u : K)∈S
    · simp [b,contactVariation92,h]
    · have hu : (u : K)∈T := (Finset.mem_union.mp (hR u.property)).resolve_left h
      simp [b,contactVariation92,h,hzero T u hu k hk]
  intro t
  calc
    _ = ∑ u, c u * contactValue92 S T (b u).1 (b u).2 t.val := by
      simp only [contactValue92,eval_finsetSum,eval_mul,eval_C,Finset.sum_mul,Finset.mul_sum,
        Finset.sum_add_distrib,mul_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro u _ <;> ac_rfl
    _ = _ := by
      rw [Finset.sum_eq_single t]
      · exact div_mul_cancel₀ _ ((contact_detection92 S T hST (hR t.property) (hR t.property)).2 rfl)
      · intro u _ h
        have hz : contactValue92 S T (b u).1 (b u).2 t.val = 0 := by
          by_contra hn
          have he := (contact_detection92 S T hST (hR u.property) (hR t.property)).1 hn
          exact h (Subtype.ext he.symm)
        rw [hz,mul_zero]
      · simp

#print axioms contact_monic_onto92
end RectangularH3.SecondReserve90
