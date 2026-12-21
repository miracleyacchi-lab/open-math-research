import CyclicHeadAssembly2320
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.G29OneTarget
open scoped BigOperators TensorProduct
open Matrix

/-- All stripes of the actual head, using the original Y and Z banks;
the appended basis coordinates are the ordinary unit columns, not marks. -/
def cyclicFill0005 {R I J : Type*} [Semiring R] {b c : Nat}
    (y : I → Fin b → R) (z : J → Fin c → R) :
    Matrix (Fin b × Fin c) ((I × Fin c) ⊕ (Fin b × J)) R :=
  fun p q => match q with
  | .inl (i,k) => if p.2 = k then y i p.1 else 0
  | .inr (l,j) => if p.1 = l then z j p.2 else 0

theorem fill_own_y_mem0005 {I J : Type*} [Fintype I] [Fintype J] {b c : Nat}
    (y : I → Fin b → ℂ) (z : J → Fin c → ℂ) (i : I) (v : Fin c → ℂ) :
    physicalPairCoordinates2320 b c (y i ⊗ₜ[ℂ] v) ∈
      LinearMap.range (cyclicFill0005 y z).mulVecLin := by
  classical
  have hh (k : Fin c) : (fun p => cyclicFill0005 y z p (.inl (i,k))) ∈
      LinearMap.range (cyclicFill0005 y z).mulVecLin :=
    ⟨Pi.single (.inl (i,k)) 1, Matrix.mulVec_single_one _ _⟩
  have hs := (LinearMap.range (cyclicFill0005 y z).mulVecLin).sum_mem
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin c))) =>
      (LinearMap.range (cyclicFill0005 y z).mulVecLin).smul_mem (v k) (hh k))
  convert hs using 1
  ext p
  simp [physical_pair_coordinates_tmul2320, cyclicFill0005, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_comm]

theorem fill_own_z_mem0005 {I J : Type*} [Fintype I] [Fintype J] {b c : Nat}
    (y : I → Fin b → ℂ) (z : J → Fin c → ℂ) (u : Fin b → ℂ) (j : J) :
    physicalPairCoordinates2320 b c (u ⊗ₜ[ℂ] z j) ∈
      LinearMap.range (cyclicFill0005 y z).mulVecLin := by
  classical
  have hh (l : Fin b) : (fun p => cyclicFill0005 y z p (.inr (l,j))) ∈
      LinearMap.range (cyclicFill0005 y z).mulVecLin :=
    ⟨Pi.single (.inr (l,j)) 1, Matrix.mulVec_single_one _ _⟩
  have hs := (LinearMap.range (cyclicFill0005 y z).mulVecLin).sum_mem
    (fun l (_ : l ∈ (Finset.univ : Finset (Fin b))) =>
      (LinearMap.range (cyclicFill0005 y z).mulVecLin).smul_mem (u l) (hh l))
  convert hs using 1
  ext p
  simp [physical_pair_coordinates_tmul2320, cyclicFill0005, Pi.smul_apply, smul_eq_mul, mul_ite]

#print axioms fill_own_y_mem0005
#print axioms fill_own_z_mem0005
end RectangularH3.G29OneTarget
