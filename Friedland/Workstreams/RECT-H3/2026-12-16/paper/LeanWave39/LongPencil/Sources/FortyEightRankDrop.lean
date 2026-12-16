import FortyEightRawRows

/-! A purely algebraic substitute for the second (column torus) limit
in TORUS §2. Take the leading-column space of the kernel inside the
raw incidence, not a separate unrelated kernel at each column. -/
namespace RectangularH3.FortyEight
open Module
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] {b : ℕ}
  (S : Submodule K (Fin b → V))

/-- Every initial relation remains a true relation after grading S. -/
theorem graded_relations (X : Submodule K (Fin b → J → V)) (hX : Split X) :
    graded (X ⊓ LinearMap.ker (quotientRows S J)) ≤
      X ⊓ LinearMap.ker (quotientRows (graded S) J) := by
  intro u hu
  have ht := (mem_graded _ u).mp hu
  constructor
  · rw [← Finset.univ_sum_single u]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨w,hw,_,he⟩ := ht j
    rw [← he]
    exact hX w hw.1 j
  · apply (mem_quotientRows _ _).mpr
    intro k
    apply (mem_graded _ _).mpr
    intro j
    obtain ⟨w,hw,hz,he⟩ := ht j
    refine ⟨_,(mem_quotientRows S w).mp hw.2 k,?_,congrFun he k⟩
    exact fun i hi => congrFun (hz i hi) k

variable [FiniteDimensional K V] [Fintype J]

theorem quotient_dimension (X : Submodule K (Fin b → J → V)) :
    finrank K (X.map (quotientRows S J)) +
      finrank K (X ⊓ LinearMap.ker (quotientRows S J) : Submodule K _) = finrank K X := by
  have h := ((quotientRows S J).domRestrict X).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← X.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h

theorem graded_quotient_le (X : Submodule K (Fin b → J → V)) (hX : Split X) :
    finrank K (X.map (quotientRows (graded S) J)) ≤ finrank K (X.map (quotientRows S J)) := by
  have hk := Submodule.finrank_mono (graded_relations S X hX)
  rw [graded_dimension] at hk
  have h₁ := quotient_dimension S X
  have h₂ := quotient_dimension (graded S) X
  omega

/-- The true sum of all αᵢ ⊗ [xᵢ⊗eⱼ] does not gain rank on replacing
the common moving preimage by its column-order initial space. -/
theorem graded_incidence_le (x : I → V) (A : Matrix I J K) :
    finrank K (incidence (graded S) x A) ≤ finrank K (incidence S x A) := by
  rw [← map_rawRows, ← map_rawRows]
  exact graded_quotient_le S _ (split_rawRows b x A)

#print axioms graded_relations
#print axioms graded_quotient_le
#print axioms graded_incidence_le
end RectangularH3.FortyEight
