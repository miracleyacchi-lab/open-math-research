import BoundarySymmetryBridge139
import BoundaryRadoBridge139

/-! BOUNDARY's global projected ranks can be tested entirely before
quotienting, at the same 3D block image and the same attainable spaces.
This avoids treating the mutable quotient coordinates as independent. -/
namespace RectangularH3.OddBoundary141

open Module Submodule
open scoped BigOperators

open RectangularH3.OddBoundary139 (joint)

/-- The measured rank in the actual global quotient is the dimension
of the unquotiented augmented span less the dimension of the one common
3D image. -/
theorem joint_actual_projection_dim {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (H : Submodule ℂ V) (A : I → Set V) (T : Finset I) :
    finrank ℂ (joint (fun i => span ℂ (H.mkQ '' A i)) T) + finrank ℂ H =
      finrank ℂ ↥(H ⊔ joint (fun i => span ℂ (A i)) T) := by
  have heq : (fun i => span ℂ (H.mkQ '' A i)) = (fun i => (span ℂ (A i)).map H.mkQ) :=
    funext fun i => (Submodule.map_span H.mkQ (A i)).symm
  rw [heq,RectangularH3.OddBoundary139.joint_map]
  exact RectangularH3.OddBoundary139.quotient_joint_dim H _

/-- Exact global endpoint: the BOUNDARY resultant evaluation is injective
when actual unquotiented sum-ranks are symmetric and have full total span
at the common marking. The rank of each individual projected subset is
not a separate assumption. -/
theorem last_from_unquotiented_symmetry {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (e : W →ₗ[ℂ] V) (he : Function.Injective e) (A : Fin n→Set V)
    (cov : e.range ⊔ joint (fun i => span ℂ (A i)) Finset.univ = ⊤)
    (codim : finrank ℂ e.range+n=finrank ℂ V)
    (sym : ∀ T Q : Finset (Fin n), T.card=Q.card →
      finrank ℂ ↥(e.range ⊔ joint (fun i => span ℂ (A i)) T) =
      finrank ℂ ↥(e.range ⊔ joint (fun i => span ℂ (A i)) Q)) :
    ∃ r : Fin n→V, (∀ i, r i∈A i) ∧ ∀ (w : W) (f : Fin n→ℂ),
      e w + ∑ i, f i • r i=0 → w=0 ∧ ∀ i, f i=0 := by
  apply RectangularH3.OddBoundary139.last_evaluation_from_symmetry e he A
  · intro T Q hc
    have h₁ := joint_actual_projection_dim e.range A T
    have h₂ := joint_actual_projection_dim e.range A Q
    have h := sym T Q hc
    omega
  · have h := joint_actual_projection_dim e.range A Finset.univ
    rw [cov,finrank_top] at h
    omega

#print axioms joint_actual_projection_dim
#print axioms last_from_unquotiented_symmetry
end RectangularH3.OddBoundary141
