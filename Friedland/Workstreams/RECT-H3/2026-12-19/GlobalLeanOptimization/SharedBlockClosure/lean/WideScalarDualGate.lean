import WideLocalSliceCapacity
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.Packet
open Matrix Module Filter Topology
noncomputable section
variable {a b c r : ℕ} {G J : Type*} [Fintype J]

/-- Paper O1 excludes nonzero bilinear conormals against the separated
factors. This is exactly the surjectivity used by the local block API. -/
theorem wide_scalar_surj_of_no_conormal {I : Type*} [Fintype I]
    (u : I → Coords a) (v : I → Coords b)
    (hzero : ∀ f : Fin a × Fin b → ℂ,
      (∀ j, (∑ p, f p * (u j p.1 * v j p.2)) = 0) → f = 0) :
    Function.Surjective (wideScalarMatrix u v).mulVec := by
  let B := wideScalarMatrix u v
  have inj : Function.Injective (fun w => Matrix.vecMul w B) := by
    intro f g h
    change f ᵥ* B = g ᵥ* B at h
    have hz : Matrix.vecMul (f-g) B=0 := by rw [Matrix.sub_vecMul,h,sub_self]
    apply sub_eq_zero.mp
    apply hzero
    intro j
    simpa only [Matrix.vecMul, dotProduct, B, wideScalarMatrix, Matrix.of_apply, Pi.zero_apply]
      using congrFun hz j
  have lin : LinearIndependent ℂ B.row := Matrix.vecMul_injective_iff.mp inj
  change Function.Surjective B.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank,lin.rank_matrix,Module.finrank_pi]

/-- Connect the exact no-conormal statement in each separated scalar plane
to a joint local witness for the unchanged physical selected block. -/
theorem wide_local_block_rank_from_no_conormals
    (cls : Fin c → G) (g : G) (R : J → WideRow r a b c)
    {I : BlockAxes cls g → Type*} [∀ k, Fintype (I k)]
    (X : ℂ → ListOf r a) (Y : ℂ → ListOf r b)
    (u : ∀ k, I k → Coords a) (v : ∀ k, I k → Coords b)
    (hrow : ∀ k i, blockBox cls g (u k i) (v k i) (axis k.val) ∈
      limitRows (fun t => wideBlockSpace cls g R (X t) (Y t)))
    (hzero : ∀ k (f : Fin a × Fin b → ℂ),
      (∀ j, (∑ p, f p * (u k j p.1 * v k j p.2)) = 0) → f = 0) :
    ∃ x y, Function.Surjective (wideBlock cls g R x y).mulVec :=
  wide_local_block_rank_from_separated_slices cls g R X Y u v hrow
    (fun k => wide_scalar_surj_of_no_conormal (u k) (v k) (hzero k))

#print axioms wide_local_block_rank_from_no_conormals
end
end RectangularH3.Packet
