import CoreFanBaseOnto197
import Mathlib.Data.Matrix.Basis

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
variable {K P Z Q : Type*} [Field K] [Fintype P] [Fintype Z]

theorem core_join_range_mono199 (F G : P → Matrix Q Z K)
    (h : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (G i).mulVecLin) :
    LinearMap.range (coreBlockMap196 fun i => (F i).mulVecLin) ≤
      LinearMap.range (coreBlockMap196 fun i => (G i).mulVecLin) := by
  classical
  rintro y ⟨w,rfl⟩
  have hi (i : P) : ∃ z : Z → K, (G i).mulVecLin z = (F i).mulVecLin (fun j => w (i,j)) :=
    h i ⟨_,rfl⟩
  choose z hz using hi
  refine ⟨fun ij => z ij.1 ij.2,?_⟩
  rw [coreBlockMap_apply197,coreBlockMap_apply197]
  exact Finset.sum_congr rfl (fun i _ => hz i)

theorem core_joined_onto_of_same_ranges199 (F G : P → Matrix Q Z K)
    (h : ∀ i, LinearMap.range (F i).mulVecLin = LinearMap.range (G i).mulVecLin)
    (hF : Function.Surjective
      (Matrix.of (fun q (iz : P × Z) => F iz.1 q iz.2)).mulVec) :
    Function.Surjective (Matrix.of (fun q (iz : P × Z) => G iz.1 q iz.2)).mulVec := by
  have he (M : P → Matrix Q Z K) :
      (coreBlockMap196 fun i => (M i).mulVecLin : (P × Z → K) →ₗ[K] (Q → K)) =
        (Matrix.of (fun q (iz : P × Z) => M iz.1 q iz.2)).mulVecLin := by
    ext v q
    rw [coreBlockMap_apply197]
    simp only [Finset.sum_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
      Fintype.sum_prod_type]
  change Function.Surjective (Matrix.of (fun q (iz : P × Z) => F iz.1 q iz.2)).mulVecLin at hF
  change Function.Surjective (Matrix.of (fun q (iz : P × Z) => G iz.1 q iz.2)).mulVecLin
  rw [←he F] at hF
  rw [←he G,← LinearMap.range_eq_top]
  exact top_unique ((LinearMap.range_eq_top.mpr hF) ▸ core_join_range_mono199 F G
    (fun i => (h i).le))

#print axioms core_joined_onto_of_same_ranges199
end RectangularH3.FortyEight.SmallWide
