import X2PhysicalSegmentMoment0245
import Mathlib.Tactic.Ring

/-! The two colored arrows in V24 §8.41/42 act on the original
coordinate labels. A single permutation gives the destination of each
arrow; its color chooses one of the first two original block coordinates.
The input and free last-block values stay on their disjoint supports. -/
namespace RectangularH3.X2
open scoped BigOperators Classical

noncomputable def segmentColoredOutput0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (r : Fin n) (π : Equiv.Perm J) (color : J → Bool)
    (owner : Bool → Fin n) (X : Fin n → J → K) (v : J) : K :=
  let u := π.symm v
  let out : Bool → K := fun b =>
    if color u = b then α (owner b) ^ (r : ℕ) * X (owner b) u else 0
  out false + out true

theorem colored_output_coordinate_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (r : Fin n) (π : Equiv.Perm J) (color : J → Bool)
    (owner : Bool → Fin n) (X : Fin n → J → K) (u : J) :
    segmentColoredOutput0245 α r π color owner X (π u) =
      α (owner (color u)) ^ (r : ℕ) * X (owner (color u)) u := by
  cases hc : color u <;> simp [segmentColoredOutput0245,hc]

/-- Given the true separated supports, every output is obtained with
one input per head coordinate and one free value per
tail coordinate. The same colored bridge is used once. -/
theorem colored_segment_split_onto_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    (αstar : K) (hs : ∀ i, αstar ≠ α i) (r : Fin n)
    (π : Equiv.Perm J) (color : J → Bool) (owner : Bool → Fin n)
    (tail : Set J) (v : J → K) :
    ∃ h y : J → K, (∀ j ∈ tail, h j = 0) ∧ (∀ j ∉ tail, y j = 0) ∧
      (∀ r' : Fin n, ∀ j,
        (∑ i, α i ^ (r' : ℕ) * segmentCoordinates0245 α αstar h y i j) +
          αstar ^ (r' : ℕ) * y j = (0:K) ^ (r' : ℕ) * h j) ∧
      (fun j => segmentColoredOutput0245 α r π color owner
        (segmentCoordinates0245 α αstar h y) j) = v := by
  classical
  let c : J → Fin n := fun u => owner (color u)
  let d : J → K := fun u =>
    if u ∈ tail then -(α (c u) ^ (r : ℕ) * segmentWeight0245 α αstar (c u))
    else α (c u) ^ (r : ℕ) * segmentWeight0245 α 0 (c u)
  let h : J → K := fun u => if u ∈ tail then 0 else v (π u) / d u
  let y : J → K := fun u => if u ∈ tail then v (π u) / d u else 0
  have hd (u : J) : d u ≠ 0 := by
    dsimp only [d]
    split
    · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (h0 _)) (segment_weight_ne_zero_0245 α hα _ hs _))
    · exact mul_ne_zero (pow_ne_zero _ (h0 _))
        (segment_weight_ne_zero_0245 α hα 0 (fun i => Ne.symm (h0 i)) _)
  refine ⟨h,y,(fun u hu => if_pos hu),(fun u hu => if_neg hu),?_,?_⟩
  · exact segment_coordinates_moment_0245 α hα αstar h y
  · funext j
    obtain ⟨u,rfl⟩ := π.surjective j
    rw [colored_output_coordinate_0245]
    change α (c u) ^ (r : ℕ) * segmentCoordinates0245 α αstar h y (c u) u = v (π u)
    have hh : α (c u) ^ (r : ℕ) * segmentCoordinates0245 α αstar h y (c u) u =
        d u * (v (π u) / d u) := by
      by_cases hu : u∈tail <;> simp only [segmentCoordinates0245,h,y,d,hu,if_true,if_false] <;> ring
    rw [hh,mul_comm,div_mul_cancel₀ _ (hd u)]

/-- Fixed upstream input: the free last-block variables prescribe the
output on transported tail labels and leave every other outgoing
coordinate equal to its exact incoming contribution. -/
theorem colored_segment_fixed_input_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    (αstar : K) (hs : ∀ i, αstar ≠ α i) (r : Fin n)
    (π : Equiv.Perm J) (color : J → Bool) (owner : Bool → Fin n)
    (tail : Set J) (h v : J → K) :
    ∃ y : J → K, (∀ j ∉ tail, y j = 0) ∧
      ∀ u, segmentColoredOutput0245 α r π color owner
          (segmentCoordinates0245 α αstar h y) (π u) =
        if u ∈ tail then v (π u)
        else α (owner (color u)) ^ (r : ℕ) *
          (segmentWeight0245 α 0 (owner (color u)) * h u) := by
  classical
  let c : J → Fin n := fun u => owner (color u)
  let b : J → K := fun u => α (c u) ^ (r : ℕ) * (segmentWeight0245 α 0 (c u) * h u)
  let d : J → K := fun u => α (c u) ^ (r : ℕ) * segmentWeight0245 α αstar (c u)
  let y : J → K := fun u => if u ∈ tail then (b u - v (π u)) / d u else 0
  have hd (u : J) : d u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (h0 _)) (segment_weight_ne_zero_0245 α hα _ hs _)
  refine ⟨y,(fun u hu => if_neg hu),?_⟩
  intro u
  rw [colored_output_coordinate_0245]
  change α (c u) ^ (r : ℕ) * segmentCoordinates0245 α αstar h y (c u) u =
    if u ∈ tail then v (π u) else b u
  have hread : α (c u) ^ (r : ℕ) * segmentCoordinates0245 α αstar h y (c u) u =
      b u - d u * y u := by
    simp only [segmentCoordinates0245,b,d,mul_sub,mul_assoc]
  rw [hread]
  by_cases ht : u ∈ tail
  · simp only [y,ht,if_true]
    rw [mul_comm (d u),div_mul_cancel₀ _ (hd u)]
    ring
  · simp [y,ht]

#print axioms colored_segment_fixed_input_0245
#print axioms colored_output_coordinate_0245
#print axioms colored_segment_split_onto_0245
end RectangularH3.X2
