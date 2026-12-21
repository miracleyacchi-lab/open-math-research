import X2PhysicalSegmentMoment0245

/-! The r=k+1 test on a coordinate outside the true support of
the last block: the shifted square Vandermonde forces that
coordinate of every input to vanish. -/
namespace RectangularH3.X2
open scoped BigOperators

theorem shifted_segment_zero_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (X : Fin n → J → K) (j : J)
    (hX : ∀ r : Fin n, (∑ i, α i ^ ((r : ℕ)+1) * X i j) = 0) :
    ∀ i, X i j = 0 := by
  let Y : Fin n → Unit → K := fun i _ => α i * X i j
  have hy : ∀ (r : Fin n) (u : Unit),
      (∑ i, α i ^ (r : ℕ) * Y i u) + (0:K) ^ (r : ℕ) * (0:K) =
        (0:K) ^ (r : ℕ) * (0:K) := by
    intro r u
    simp only [Y,mul_zero,add_zero]
    simpa only [pow_succ,mul_assoc] using hX r
  have hh := segment_coordinates_unique_0245 α hα 0 (fun _ => 0) (fun _ => 0) Y hy
  intro i
  have hi := congrFun (congrFun hh i) ()
  change α i * X i j = segmentCoordinates0245 α 0 (fun _ : Unit => 0) (fun _ => 0) i () at hi
  simp only [segmentCoordinates0245,mul_zero,sub_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (hn i)

#print axioms shifted_segment_zero_0245
end RectangularH3.X2
