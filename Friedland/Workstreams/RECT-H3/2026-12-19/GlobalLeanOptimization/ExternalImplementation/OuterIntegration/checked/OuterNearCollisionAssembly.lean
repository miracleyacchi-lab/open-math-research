import OuterNearPhysicalProbe
import OuterNearCollisionOwnerFrame

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W O : Type} [Fintype I] [Fintype W] [Fintype O]
variable [DecidableEq I] [DecidableEq W] {b c r m : ℕ}

/-- Exact endpoint for one selected collision group. Every premise
speaks about the same evaluated raw owner/response factors. No row rank
of the corrected system is a premise. -/
theorem collision_actual_selected_onto
    (A0 A1 : Matrix O (Fin b × Fin c) ℂ)
    (D : Matrix (CollisionIndex I W) (Fin b × Fin c) ℂ)
    (u : Matrix (CollisionIndex I W) O ℂ)
    (ownerY : O → Coords b) (ownerZ : O → Coords c)
    (S : CollisionSites I W m) (y : ListOf r b) (z : ListOf r c)
    (src : Fin m → Fin r) (s : Fin r → ℂ) (v : Fin m → ℂ)
    (Q : Coords b →ₗ[ℂ] (CollisionIndex I W → ℂ)) (T : Coords c →ₗ[ℂ] ℂ)
    (t : I → ℂ) (c₀ : W → ℂ) (ε : ℂ)
    (hA0 : A0=nearPairRows ownerY ownerZ)
    (hOwner : ∀ o, Q (ownerY o)=0 ∨ T (ownerZ o)=0)
    (hD : D-u*A1=nearPairRows (collisionPhysical S y src s v)
      (fun row => z (src (Sum.elim S.evaluation (fun q => S.evaluation q.2) row))))
    (hZ : ∀ i, T (z (src (S.evaluation i)))=1)
    (hE : ∀ i, Q (y (src (S.evaluation i)))=collisionAxis (.inl i))
    (hP : ∀ w i, Q (y (src (S.privateLabel w i)))=collisionAxis (.inr (w,i)))
    (hAnchor : ∀ w, Q (y (src (S.anchor w)))=0)
    (hse : ∀ i, s (src (S.evaluation i))=t i)
    (hsp : ∀ w i, s (src (S.privateLabel w i))=t i+c₀ w*ε)
    (hve : ∀ i, v (S.evaluation i)=0)
    (hvp : ∀ w i, v (S.privateLabel w i)=1)
    (hd : (collisionMinor t c₀ ε).det≠0) :
    (∀ w, Matrix.vecMul w ((D-u*A1)*ownerKernelFrame A0)=0 → w=0) ∧
    ∀ y₀, ∃ x, A0.mulVec x=0 ∧ (D-u*A1).mulVec x=y₀ := by
  apply collision_onto_actual_owner_frame A0 A1 D u (nearPhysicalProbe Q T) t c₀ ε
  · rw [hA0]
    exact near_probe_annihilates ownerY ownerZ Q T hOwner
  · exact (near_collision_selected_probe (D-u*A1) S y z src s v Q T hD hZ).trans
      (collision_readback_eq S y src s v Q t c₀ ε hE hP hAnchor hse hsp hve hvp)
  · exact hd

#print axioms collision_actual_selected_onto
end
end RectangularH3.PaperOuter44.Receiver
