import X2PhysicalSegmentOutput0245

/-! Recover the unique local history in the no-wrap r=k step:
the outgoing colored column separates the input head and the free
tail using the nonzero Lagrange coefficients at the actual nodes. -/
namespace RectangularH3.X2
open scoped BigOperators

theorem colored_segment_inputs_unique_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    (αstar : K) (hs : ∀ i, αstar ≠ α i) (r : Fin n)
    (π : Equiv.Perm J) (color : J → Bool) (owner : Bool → Fin n)
    (tail : Set J) (h h' y y' : J → K)
    (hh : ∀ j ∈ tail, h j = 0) (hh' : ∀ j ∈ tail, h' j = 0)
    (hy : ∀ j ∉ tail, y j = 0) (hy' : ∀ j ∉ tail, y' j = 0)
    (he : ∀ v, segmentColoredOutput0245 α r π color owner
        (segmentCoordinates0245 α αstar h y) v =
      segmentColoredOutput0245 α r π color owner
        (segmentCoordinates0245 α αstar h' y') v) :
    h = h' ∧ y = y' := by
  classical
  have hx (j : J) : h j = h' j ∧ y j = y' j := by
    let i := owner (color j)
    have ht := he (π j)
    rw [colored_output_coordinate_0245,colored_output_coordinate_0245] at ht
    change α i ^ (r : ℕ) * segmentCoordinates0245 α αstar h y i j =
      α i ^ (r : ℕ) * segmentCoordinates0245 α αstar h' y' i j at ht
    have e := mul_left_cancel₀ (pow_ne_zero (r:ℕ) (h0 i)) ht
    by_cases hm : j ∈ tail
    · refine ⟨(hh j hm).trans (hh' j hm).symm,?_⟩
      simp only [segmentCoordinates0245,hh j hm,hh' j hm,mul_zero,zero_sub,neg_inj] at e
      exact mul_left_cancel₀ (segment_weight_ne_zero_0245 α hα _ hs i) e
    · refine ⟨?_,(hy j hm).trans (hy' j hm).symm⟩
      simp only [segmentCoordinates0245,hy j hm,hy' j hm,mul_zero,sub_zero] at e
      exact mul_left_cancel₀ (segment_weight_ne_zero_0245 α hα 0 (fun i => Ne.symm (h0 i)) i) e
  exact ⟨funext fun j => (hx j).1,funext fun j => (hx j).2⟩

#print axioms colored_segment_inputs_unique_0245
end RectangularH3.X2
