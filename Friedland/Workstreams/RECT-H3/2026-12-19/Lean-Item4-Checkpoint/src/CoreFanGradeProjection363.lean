import CoreFanContactTensor286

/-! Identify the dimension of an outside coefficient plane in the
actual graded quotient. The two input dimensions are the equal-size
intersection ranks on the symmetric generic incidence locus. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

theorem fan_grade_outside_projection_rank363
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (next other : Submodule K V) (r2 : ℕ)
    (hSize : finrank K other = finrank K next)
    (hMeet : finrank K ↥(next ⊓ other) = r2) :
    finrank K (range (next.mkQ.domRestrict other))=finrank K next-r2 ∧
    finrank K next-r2 ≤ finrank K V-finrank K next := by
  let q := next.mkQ.domRestrict other
  have hker : ker q = (next ⊓ other).comap other.subtype := by
    rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ,Submodule.comap_inf]
    simp
  have hwidth := q.finrank_range_add_finrank_ker
  rw [hker,(Submodule.comapSubtypeEquivOfLe (show next ⊓ other ≤ other from inf_le_right)).finrank_eq,
    hMeet,hSize] at hwidth
  have hProjection : finrank K (range q)=finrank K next-r2 := by omega
  have hQuot := next.finrank_quotient_add_finrank
  have hbound := Submodule.finrank_le (range q)
  exact ⟨hProjection, by omega⟩

#print axioms fan_grade_outside_projection_rank363
end RectangularH3.FortyEight.SmallWide
