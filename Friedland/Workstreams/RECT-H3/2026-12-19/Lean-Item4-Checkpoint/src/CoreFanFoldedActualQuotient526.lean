import CoreFanFoldedQuotientCover525
import CoreFanActualOuterAxis492

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem folded_actual_quotient526 {a b c r : ℕ} {σ I : Type*} [Fintype I]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (j : Fin r)
    (F : I → actualCoefficient460 inc f x ∅)
    (hLin : LinearIndependent ℂ (fun i =>
      (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) j).mulVecLin (F i).val))
    (hDim : finrank ℂ (actualCoefficient460 inc f x ∅) =
      finrank ℂ (actualCoefficient460 inc f x {j}) + Fintype.card I) :
    let Z := actualCoefficient460 inc f x ∅
    let U := Submodule.span ℂ (Set.range F)
    Function.Surjective (U.mkQ.domRestrict
      (outerPairPlane449 (literalMarkOf294 (x ∘ inc)) Z j)) := by
  dsimp only
  let Z := actualCoefficient460 inc f x ∅
  let A := (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) j).mulVecLin.comp Z.subtype
  have hK : ker A=outerPairPlane449 (literalMarkOf294 (x ∘ inc)) Z j := rfl
  have hN := A.finrank_range_add_finrank_ker
  have hM : (ker A).map Z.subtype=actualCoefficient460 inc f x {j} := by
    rw [hK]
    exact actual_outer_axis492 inc f x j
  have hKdim : finrank ℂ (ker A)=finrank ℂ (actualCoefficient460 inc f x {j}) := by
    rw [← hM,Submodule.finrank_map_subtype_eq]
  have hW : finrank ℂ (range A)=Fintype.card I := by
    change finrank ℂ (range A) + finrank ℂ (ker A) = finrank ℂ (actualCoefficient460 inc f x ∅) at hN
    rw [hKdim] at hN
    omega
  rw [← hK]
  exact folded_quotient_cover_of_width525 A F hLin hW

#print axioms folded_actual_quotient526
end
end RectangularH3.FortyEight.SmallWide
