import SecondReserveDegree91

/-! Transverse diagonal contact at an explicit root-partition product. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def contactVariation92 (S T : Finset K) (u : K) : K[X] × K[X] :=
  if u∈S then (nodesPoly (S.erase u),0) else (0,nodesPoly (T.erase u))

noncomputable def contactValue92 (S T : Finset K) (du dv : K[X]) (t : K) : K :=
  du.eval t * (nodesPoly T).eval t + (nodesPoly S).eval t * dv.eval t

theorem contact_detection92 (S T : Finset K) (hST : Disjoint S T)
    {u t : K} (hu : u∈S∪T) (ht : t∈S∪T) :
    contactValue92 S T (contactVariation92 S T u).1 (contactVariation92 S T u).2 t ≠ 0 ↔ t=u := by
  have ne_eval (V : Finset K) : (nodesPoly V).eval t ≠ 0 ↔ t∉V :=
    not_congr (nodes_eval_zero V t)
  by_cases h : u∈S
  · unfold contactValue92 contactVariation92
    simp only [if_pos h,eval_zero,mul_zero,add_zero]
    rw [mul_ne_zero_iff,ne_eval,ne_eval]
    rcases Finset.mem_union.mp ht with hs|ht'
    · have hn : t∉T := Finset.disjoint_left.mp hST hs
      simp [Finset.mem_erase,hs,hn]
    · have he : t ≠ u := fun e => (Finset.disjoint_left.mp hST h) (e ▸ ht')
      simp [ht',he]
  · have h' : u∈T := (Finset.mem_union.mp hu).resolve_left h
    unfold contactValue92 contactVariation92
    simp only [if_neg h,eval_zero,zero_mul,zero_add]
    rw [mul_ne_zero_iff,ne_eval,ne_eval]
    rcases Finset.mem_union.mp ht with hs|ht'
    · have he : t ≠ u := fun e => h (e ▸ hs)
      simp [hs,he]
    · have hn : t∉S := fun hs => (Finset.disjoint_left.mp hST hs) ht'
      simp [Finset.mem_erase,ht',hn]

/-- The two factor variations independently detect every retained node. -/
theorem contact_onto92 (S T R : Finset K) (hST : Disjoint S T) (hR : R⊆S∪T)
    (rhs : ↥R → K) :
    ∃ du dv : K[X], ∀ t : ↥R, contactValue92 S T du dv t = rhs t := by
  let b (u : ↥R) := contactVariation92 S T (u : K)
  let c (u : ↥R) := rhs u / contactValue92 S T (b u).1 (b u).2 u.val
  refine ⟨∑ u, C (c u) * (b u).1,∑ u, C (c u) * (b u).2,?_⟩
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

#print axioms contact_detection92
#print axioms contact_onto92
end RectangularH3.SecondReserve90
