import CoreFanFlagSymmetry460
import CoreFanCoefficientWidths452

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact

theorem actual_coefficient_insert482 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) (i : Fin r) :
    actualCoefficient460 inc f x (insert i U) =
      actualCoefficient460 inc f x U ⊓
        ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i).mulVecLin := by
  ext v
  simp only [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨⟨hz,fun j => h ⟨j.val,Finset.mem_insert_of_mem j.property⟩⟩,
      h ⟨i,Finset.mem_insert_self i U⟩⟩
  · rintro ⟨⟨hz,h⟩,hi⟩
    refine ⟨hz,fun j => ?_⟩
    rcases Finset.mem_insert.mp j.property with hj|hj
    · simpa only [hj] using hi
    · exact h ⟨j.val,hj⟩

/-- On the same original Gram open, every fresh outside label
projects with exactly the width lost by the next label, and consecutive
losses are nonincreasing. -/
theorem actual_coefficient_exchange482 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) s ≠ 0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let Z := actualCoefficient460 Sum.inl (fanRawWord307 s) x
      ∀ (U : Finset (Fin r)) (i j : Fin r), i ∉ U → j ∉ U →
        (finrank ℂ ↥(Z (insert i U)):ℝ) - finrank ℂ ↥(Z (insert j (insert i U))) ≤
          (finrank ℂ ↥(Z U):ℝ) - finrank ℂ ↥(Z (insert i U)) ∧
        finrank ℂ ((Z (insert j U)).map (Z (insert i U)).mkQ) +
          finrank ℂ ↥(Z (insert j (insert i U))) = finrank ℂ ↥(Z (insert i U))) := by
  apply (raw_coefficient_symmetric460 s hD).mono
  intro x hx
  dsimp only
  intro U i j hi hj
  have hcard : (insert i U).card = (insert j U).card := by
    rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj]
  have hs := hx _ _ hcard
  rw [actual_coefficient_insert482 _ _ _ U i,actual_coefficient_insert482 _ _ _ U j] at hs
  rw [actual_coefficient_insert482 _ _ _ (insert i U) j,
    actual_coefficient_insert482 _ _ _ U i,actual_coefficient_insert482 _ _ _ U j]
  exact ⟨coefficient_losses_nonincrease452 _ _ _ hs,outside_projected_width452 _ _ _ hs⟩

#print axioms actual_coefficient_exchange482
end RectangularH3.FortyEight.SmallWide
