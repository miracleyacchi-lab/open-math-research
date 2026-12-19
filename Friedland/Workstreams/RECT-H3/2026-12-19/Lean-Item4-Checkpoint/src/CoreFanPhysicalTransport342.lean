import CoreFanPhysicalRecord323
import CoreFanCompleteSlots197

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

universe u v w
variable {A : Type u} {B : Type v} {U V I : Type*}

/-- Apply the two ambient changes of basis to the same literal matrix. -/
def physicalMatrixTransport342
    (P : (A → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (B → ℂ) ≃ₗ[ℂ] (V → ℂ)) :
    (A → B → ℂ) ≃ₗ[ℂ] (U → V → ℂ) :=
  (LinearEquiv.piCongrRight (fun _ : A => Q)).trans
    ((Matrix.transposeLinearEquiv A V ℂ ℂ).trans
      ((LinearEquiv.piCongrRight (fun _ : V => P)).trans
        (Matrix.transposeLinearEquiv V U ℂ ℂ)))

theorem physicalMatrixTransport_prod342
    (P : (A → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (B → ℂ) ≃ₗ[ℂ] (V → ℂ))
    (x : A → ℂ) (y : B → ℂ) :
    physicalMatrixTransport342 P Q (fun a b => x a * y b) =
      fun u v => P x u * Q y v := by
  funext u v
  change P (fun a => Q (fun b => x a * y b) v) u = _
  have he : (fun a => Q (fun b => x a * y b) v) = (Q y v) • x := by
    funext a
    change Q (x a • y) v = Q y v * x a
    rw [map_smul]
    exact mul_comm _ _
  rw [he, map_smul]
  exact mul_comm _ _

/-- The two own radial vectors and every first/second velocity are
transported together. In particular no new independent tangent columns
are introduced by normalization. -/
theorem physicalMatrixTransport_cross342 [DecidableEq U] [DecidableEq V]
    (P : (A → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (B → ℂ) ≃ₗ[ℂ] (V → ℂ))
    (x dx : A → ℂ) (y dy : B → ℂ) (p : U) (q : V)
    (hx : P x = Pi.single p 1) (hy : Q y = Pi.single q 1) :
    physicalMatrixTransport342 P Q (fun a b => x a * dy b + dx a * y b) =
      literalCrossMap320 p q (P dx,Q dy) := by
  change physicalMatrixTransport342 P Q
    ((fun a b => x a * dy b) + (fun a b => dx a * y b)) = _
  rw [map_add, physicalMatrixTransport_prod342, physicalMatrixTransport_prod342, hx, hy]
  funext u v
  by_cases hp : p = u <;> by_cases hq : q = v <;>
    simp [literalCrossMap320, hp, hq, eq_comm]

/-- A linearly independent selected family sits in one common ambient
frame; its coordinate vectors are exactly the selected singletons. -/
theorem physicalFrame342 {D : Type w} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
    (x : I → D) (hx : LinearIndependent ℂ x) :
    ∃ (U : Type w) (_ : Finite U) (_ : DecidableEq U) (p : I ↪ U)
      (P : D ≃ₗ[ℂ] (U → ℂ)), ∀ i, P (x i) = Pi.single (p i) 1 := by
  classical
  obtain ⟨U, E, p, _, hE, _, _⟩ :=
    linearMap_complete_zero197 (K := ℂ) x hx (fun _ => (0 : ℂ))
  let : Finite U := E.linearIndependent.finite
  refine ⟨U, inferInstance, inferInstance, p, E.equivFun, ?_⟩
  intro i
  rw [← hE i]
  funext j
  by_cases h : j = p i <;> simp [h, eq_comm]

/-- Both normalized ambient frames are chosen once for the whole roster.
The chart change preserves each actual contact test with the two own
gauge coordinates set to zero. -/
theorem physicalNormalizedContact342 [Finite A] [Finite B]
    (x : I → A → ℂ) (y : I → B → ℂ)
    (hx : LinearIndependent ℂ x) (hy : LinearIndependent ℂ y) :
    ∃ (U : Type u) (V : Type v) (_ : Finite U) (_ : Finite V)
      (_ : DecidableEq U) (_ : DecidableEq V) (p : I ↪ U) (q : I ↪ V)
      (P : (A → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (B → ℂ) ≃ₗ[ℂ] (V → ℂ)),
      (∀ i, P (x i) = Pi.single (p i) 1 ∧ Q (y i) = Pi.single (q i) 1) ∧
      ∀ (S : Submodule ℂ (A → B → ℂ)) i dx dy,
        (P dx,Q dy) ∈ literalCrossDomain320 (p i) (q i)
          (S.map (physicalMatrixTransport342 P Q).toLinearMap) ↔
        (fun a b => x i a * dy b + dx a * y i b) ∈ S ∧
          P dx (p i) = 0 ∧ Q dy (q i) = 0 := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  obtain ⟨U, hU, dU, p, P, hP⟩ := physicalFrame342 x hx
  obtain ⟨V, hV, dV, q, Q, hQ⟩ := physicalFrame342 y hy
  refine ⟨U,V,hU,hV,dU,dV,p,q,P,Q,fun i => ⟨hP i,hQ i⟩,?_⟩
  intro S i dx dy
  have he := physicalMatrixTransport_cross342 P Q (x i) dx (y i) dy
    (p i) (q i) (hP i) (hQ i)
  change
    ((literalCrossMap320 (p i) (q i) (P dx,Q dy) ∈
      S.map (physicalMatrixTransport342 P Q).toLinearMap ∧ P dx (p i) = 0) ∧
      Q dy (q i) = 0) ↔ _
  rw [← he, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, and_assoc]


/-- The actual second-factor projection is conjugated by the same coordinate
change as the tangent. Its own zero, contact zero, and other independence
are retained in the normalized frame used by the low charge. -/
theorem physicalProjectionTransport342 [DecidableEq U] [DecidableEq V]
    (x : I → A → ℂ) (y : I → B → ℂ)
    (p : I ↪ U) (q : I ↪ V)
    (P : (A → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (B → ℂ) ≃ₗ[ℂ] (V → ℂ))
    (hP : ∀ i, P (x i) = Pi.single (p i) 1)
    (hQ : ∀ i, Q (y i) = Pi.single (q i) 1)
    (S : Submodule ℂ (A → B → ℂ))
    {J : Type*} (other : I → J → I)
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (F : ∀ i, (B → ℂ) →ₗ[ℂ] W i)
    (hF : ∀ (i : I) (dx : A → ℂ) (dy : B → ℂ), (fun a b => x i a * dy b + dx a * y i b) ∈ S → F i dy = 0)
    (hOwn : ∀ i, F i (y i) = 0)
    (hOther : ∀ i, LinearIndependent ℂ (fun j => F i (y (other i j)))) :
    let F' (i : I) := (F i).comp Q.symm.toLinearMap
    (∀ i (z : literalCrossDomain320 (p i) (q i)
      (S.map (physicalMatrixTransport342 P Q).toLinearMap)), F' i z.val.2 = 0) ∧
    (∀ i, F' i (Pi.single (q i) 1) = 0) ∧
    (∀ i, LinearIndependent ℂ (fun j => F' i (Pi.single (q (other i j)) 1))) := by
  refine ⟨?_,?_,?_⟩
  · intro i z
    apply hF i (P.symm z.val.1) (Q.symm z.val.2)
    have hz : literalCrossMap320 (p i) (q i) (z.val.1,z.val.2) ∈
        S.map (physicalMatrixTransport342 P Q).toLinearMap := z.property.1.1
    have he := physicalMatrixTransport_cross342 P Q (x i) (P.symm z.val.1)
      (y i) (Q.symm z.val.2) (p i) (q i) (hP i) (hQ i)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
    rw [← he, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hz
    exact hz
  · intro i
    change F i (Q.symm (Pi.single (q i) 1)) = 0
    rw [← hQ i, LinearEquiv.symm_apply_apply]
    exact hOwn i
  · intro i
    change LinearIndependent ℂ (fun j => F i (Q.symm (Pi.single (q (other i j)) 1)))
    simpa only [← hQ, LinearEquiv.symm_apply_apply] using hOther i

#print axioms physicalNormalizedContact342
#print axioms physicalProjectionTransport342
end
end RectangularH3.FortyEight.SmallWide
