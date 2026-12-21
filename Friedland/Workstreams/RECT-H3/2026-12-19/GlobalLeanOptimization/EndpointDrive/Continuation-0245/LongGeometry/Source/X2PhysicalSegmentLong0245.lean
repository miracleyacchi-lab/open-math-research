import X2PhysicalSegmentMoment0245

/-! V24 §8.42, one extra moment. Include the final node α* in
the same Vandermonde system. Its α*=nonzero and its separations
are actual inputs, not assertions about genericity. -/
namespace RectangularH3.X2
open scoped BigOperators

def segmentLastNode0245 {K : Type*} {n : ℕ} (α : Fin n → K) (αstar : K) :
    Fin (n+1) → K := Fin.lastCases αstar α

theorem segment_last_node_injective_0245 {K : Type*} {n : ℕ}
    (α : Fin n → K) (αstar : K) (hi : Function.Injective α)
    (hs : ∀ i, αstar ≠ α i) :
    Function.Injective (segmentLastNode0245 α αstar) := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => intro _; rfl
    | cast j => intro e; exact (hs j (by simpa [segmentLastNode0245] using e)).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => intro e; exact (hs i (by simpa [segmentLastNode0245] using e.symm)).elim
    | cast j =>
      intro e
      exact congrArg Fin.castSucc (hi (by simpa [segmentLastNode0245] using e))

theorem segment_long_exact_coordinates_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (αstar : K) (hi : Function.Injective α)
    (hs : ∀ i, αstar ≠ α i) (h y : J → K) (X : Fin n → J → K)
    (hX : ∀ (r : Fin (n+1)) (j : J),
      (∑ i, α i ^ (r : ℕ) * X i j) + αstar ^ (r : ℕ) * y j =
        (0:K) ^ (r : ℕ) * h j) :
    (∀ i j, X i j = segmentWeight0245 (segmentLastNode0245 α αstar) 0 i.castSucc * h j) ∧
      (∀ j, y j = segmentWeight0245 (segmentLastNode0245 α αstar) 0 (Fin.last n) * h j) := by
  let β := segmentLastNode0245 α αstar
  let Z : Fin (n+1) → J → K := Fin.lastCases y X
  have hz : ∀ (r : Fin (n+1)) (j : J),
      (∑ i, β i ^ (r : ℕ) * Z i j) + (0:K) ^ (r : ℕ) * 0 =
        (0:K) ^ (r : ℕ) * h j := by
    intro r j
    simpa [Fin.sum_univ_castSucc,β,Z,segmentLastNode0245] using hX r j
  have eq := segment_coordinates_unique_0245 β
    (segment_last_node_injective_0245 α αstar hi hs) 0 h (fun _ => 0) Z hz
  constructor
  · intro i j
    simpa [Z,β,segmentCoordinates0245] using congrFun (congrFun eq i.castSucc) j
  · intro j
    simpa [Z,β,segmentCoordinates0245] using congrFun (congrFun eq (Fin.last n)) j

theorem segment_long_input_vanishes_off_tail_0245
    {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (αstar : K) (hi : Function.Injective α)
    (hs : ∀ i, αstar ≠ α i) (ha : ∀ i, α i ≠ 0) (has : αstar ≠ 0)
    (h y : J → K) (X : Fin n → J → K)
    (hX : ∀ (r : Fin (n+1)) (j : J),
      (∑ i, α i ^ (r : ℕ) * X i j) + αstar ^ (r : ℕ) * y j =
        (0:K) ^ (r : ℕ) * h j)
    (j : J) (hy : y j = 0) : h j = 0 ∧ ∀ i, X i j = 0 := by
  obtain ⟨hrow, hlast⟩ := segment_long_exact_coordinates_0245 α αstar hi hs h y X hX
  have hβ : ∀ i, (0:K) ≠ segmentLastNode0245 α αstar i := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [segmentLastNode0245] using Ne.symm has
    | cast i => simpa [segmentLastNode0245] using Ne.symm (ha i)
  have hn := segment_weight_ne_zero_0245 (segmentLastNode0245 α αstar)
    (segment_last_node_injective_0245 α αstar hi hs) 0 hβ (Fin.last n)
  have h0 : h j = 0 := (mul_eq_zero.mp ((hlast j).symm.trans hy)).resolve_left hn
  exact ⟨h0, fun i => by rw [hrow,h0,mul_zero]⟩

#print axioms segment_long_exact_coordinates_0245
#print axioms segment_long_input_vanishes_off_tail_0245
end RectangularH3.X2
