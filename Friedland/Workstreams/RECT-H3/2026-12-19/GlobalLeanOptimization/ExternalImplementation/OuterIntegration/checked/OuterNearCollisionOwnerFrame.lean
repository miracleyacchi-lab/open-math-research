import OuterNearCollisionMinor
import OuterActualKernelFrame

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
noncomputable section
variable {I W O J : Type} [Fintype I] [Fintype W] [Fintype O] [Fintype J]
variable [DecidableEq I] [DecidableEq W]

/-- A column probe annihilating the actual owner rows can be compared in
the basis returned by ownerKernelFrame, not in a different quotient.
The readback and its determinant refer to the same corrected matrix. -/
theorem collision_onto_actual_owner_frame
    (A0 A1 : Matrix O J ℂ) (D : Matrix (CollisionIndex I W) J ℂ)
    (u : Matrix (CollisionIndex I W) O ℂ)
    (P0 : Matrix J (CollisionIndex I W) ℂ)
    (t : I → ℂ) (c : W → ℂ) (ε : ℂ)
    (hP0 : A0*P0=0) (hRead : (D-u*A1)*P0=collisionMinor t c ε)
    (hDet : (collisionMinor t c ε).det≠0) :
    (∀ w, Matrix.vecMul w ((D-u*A1)*ownerKernelFrame A0)=0 → w=0) ∧
    ∀ y, ∃ x, A0.mulVec x=0 ∧ (D-u*A1).mulVec x=y := by
  classical
  let P := ownerKernelFrame A0
  have hz (j : CollisionIndex I W) : A0.mulVec (fun p => P0 p j)=0 := by
    funext o
    exact congrFun (congrFun hP0 o) j
  choose d hd using fun j : CollisionIndex I W =>
    (ownerKernelFrame_exact A0).2 _ (hz j)
  let T : Matrix _ (CollisionIndex I W) ℂ := Matrix.of fun p j => d j p
  have hT : P*T=P0 := by
    ext p j
    exact congrFun (hd j) p
  have hn (w : CollisionIndex I W → ℂ) :
      Matrix.vecMul w ((D-u*A1)*P)=0 → w=0 := by
    intro h
    have he : Matrix.vecMul w (collisionMinor t c ε)=0 := by
      rw [← hRead,← hT,← Matrix.mul_assoc,← Matrix.vecMul_vecMul,h,Matrix.zero_vecMul]
    have hi := Matrix.vecMul_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hDet))
    apply hi
    change Matrix.vecMul w (collisionMinor t c ε) = Matrix.vecMul 0 (collisionMinor t c ε)
    simpa only [Matrix.zero_vecMul] using he
  exact ⟨hn, outer_corrected_response_from_owner_frame A0 A1 D u hn⟩

#print axioms collision_onto_actual_owner_frame
end
end RectangularH3.PaperOuter44.Receiver
