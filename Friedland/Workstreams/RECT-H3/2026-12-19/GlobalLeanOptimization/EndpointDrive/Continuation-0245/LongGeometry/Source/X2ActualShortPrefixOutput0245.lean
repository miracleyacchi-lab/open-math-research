import X2PhysicalSegmentOutput0245
import X2SegmentPrefixSupport0245

/-! The r=k, no-wrap step in §8.43 on the actual rotated labels.
We do not just count u+w; the prescribed prefix is attained on the
original input and unused last-block supports. -/
namespace RectangularH3.X2
open scoped BigOperators

theorem actual_short_prefix_output_0245 {K : Type*} [Field K] {n v w u : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    (αstar : K) (hs : ∀ i, αstar ≠ α i) (r : Fin n)
    (π : Equiv.Perm (Fin v)) (hπ : ∀ a, (π a).val = (a.val+w)%v)
    (color : Fin v → Bool) (owner : Bool → Fin n)
    (hw : w < v)
    (out : Fin v → K) (hout : ∀ j, u+w ≤ j.val → out j = 0) :
    ∃ h y : Fin v → K,
      (∀ j, u ≤ j.val → h j = 0) ∧
      (∀ j, j.val+w < v → y j = 0) ∧
      (∀ r' : Fin n, ∀ j,
        (∑ i, α i ^ (r' : ℕ) * segmentCoordinates0245 α αstar h y i j) +
          αstar ^ (r' : ℕ) * y j = (0:K) ^ (r' : ℕ) * h j) ∧
      (fun j => segmentColoredOutput0245 α r π color owner
        (segmentCoordinates0245 α αstar h y) j) = out := by
  let tail : Set (Fin v) := {j | v ≤ j.val+w}
  obtain ⟨h,y,hh,hy,hm,ho⟩ :=
    colored_segment_split_onto_0245 α hα h0 αstar hs r π color owner tail out
  refine ⟨h,y,?_,(fun j hj => hy j (Nat.not_le.mpr hj)),hm,ho⟩
  intro j hj
  by_cases ht : j ∈ tail
  · exact hh j ht
  · have hdest : u+w ≤ (π j).val := by
      rw [hπ]
      apply Nat.le_of_not_gt
      intro he
      rcases (segment_short_prefix_support_0245 j.isLt hw).mp he with hin | hin
      · omega
      · exact ht hin
    have hzero := hout (π j) hdest
    have e := congrFun ho (π j)
    rw [colored_output_coordinate_0245, hzero,
      show segmentCoordinates0245 α αstar h y (owner (color j)) j =
          segmentWeight0245 α 0 (owner (color j)) * h j by
        rw [segmentCoordinates0245,hy j ht,mul_zero,sub_zero],
      ← mul_assoc] at e
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (pow_ne_zero _ (h0 _))
        (segment_weight_ne_zero_0245 α hα 0 (fun i => Ne.symm (h0 i)) _))

#print axioms actual_short_prefix_output_0245
end RectangularH3.X2
