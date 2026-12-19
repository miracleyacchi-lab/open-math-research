import CoreFanCoefficientPhysicalWidth509
import CoreFanActualOuterAxis492

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem folded_width_dimension529 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) :
    let R := rawRadialSpan313 (x ∘ inc)
    let S := extendedContact308 inc f x
    let T := rawPairTangent313 (x ∘ inc) i
    let Z := actualCoefficient460 inc f x ∅
    let A := (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i).mulVecLin
    finrank ℂ (Z.map A) =
      finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) := by
  dsimp only
  let Z := actualCoefficient460 inc f x ∅
  let A := (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i).mulVecLin
  let D := A.comp Z.subtype
  have hRange : range D=Z.map A := by rw [show D=A.comp Z.subtype from rfl,
    LinearMap.range_comp,Submodule.range_subtype]
  have hKer : ker D=outerPairPlane449 (literalMarkOf294 (x ∘ inc)) Z i := rfl
  have hKerMap : (ker D).map Z.subtype=actualCoefficient460 inc f x {i} := by
    rw [hKer]
    exact actual_outer_axis492 inc f x i
  have hKd : finrank ℂ (ker D)=finrank ℂ (actualCoefficient460 inc f x {i}) := by
    rw [← hKerMap,Submodule.finrank_map_subtype_eq]
  have hd := D.finrank_range_add_finrank_ker
  rw [hRange,hKd] at hd
  have h := actual_coefficient_physical_width509 inc f x i
  dsimp only at h
  change finrank ℂ (Z.map A) + finrank ℂ (actualCoefficient460 inc f x {i}) =
    finrank ℂ (actualCoefficient460 inc f x ∅) at hd
  change finrank ℂ (Z.map A) = _
  omega

#print axioms folded_width_dimension529
end
end RectangularH3.FortyEight.SmallWide
