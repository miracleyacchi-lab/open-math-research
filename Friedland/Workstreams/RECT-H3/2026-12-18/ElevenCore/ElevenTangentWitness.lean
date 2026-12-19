import ElevenGeometricWitness
import ElevenReserveRow

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def concreteIncidence (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :=
  globalIncidenceDifferential
    (fun t => blockWidth (typ t))
    (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
    (concreteQuotientMap typ x)
    (fun s j u => coordX x s j.val u.val)
    (fun s j v => coordY x s j.val v.val)

noncomputable def concreteMarkedDifferential (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :=
  globalMarkedDifferential
    (fun t => blockWidth (typ t))
    (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
    (concreteMarkedSpace typ x)

theorem adjacent_tangent_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective ((concreteQuotientMap typ x s).comp
        (rowEmbedding (blockWidth (typ s)) i))) ∧
      Function.Surjective ((concreteMarkedDifferential typ x).domRestrict
        (concreteIncidence typ x).ker) := by
  obtain ⟨x,hd,hi,hj⟩ := adjacent_geometric_witness typ q ht
  refine ⟨x,hd,hi,?_⟩
  apply marked_direction_in_incidence_kernel
  exact hj

#print axioms adjacent_tangent_witness

/-- In the incidence chart with independently varying quotient map,
the quotient-map component alone realizes arbitrary incidence values. -/
theorem incidence_evaluation_surjective
    {J W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (p : J → W) (hp : LinearIndependent ℂ p) :
    Function.Surjective (fun Q : W →ₗ[ℂ] V => fun j => Q (p j)) := by
  intro w
  obtain ⟨I,b,Q,hb,hQ,hzero⟩ :=
    reserve_row_with_complement p hp w
  exact ⟨Q, funext hQ⟩

/-- Incidence differential for product variations and an independently
varying quotient map. The product variations may be set to zero. -/
theorem incidence_product_derivative_surjective
    {J W V X Y : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    (T : X →ₗ[ℂ] Y →ₗ[ℂ] W)
    (x : J → X) (y : J → Y)
    (Q : W →ₗ[ℂ] V)
    (hp : LinearIndependent ℂ (fun j => T (x j) (y j))) :
    Function.Surjective (fun z : (W →ₗ[ℂ] V) × ((J → X) × (J → Y)) =>
      fun j => z.1 (T (x j) (y j)) +
        Q (T (z.2.1 j) (y j) + T (x j) (z.2.2 j))) := by
  intro w
  obtain ⟨R,hR⟩ := incidence_evaluation_surjective
    (V := V) (fun j => T (x j) (y j)) hp w
  refine ⟨(R,0,0), ?_⟩
  funext j
  have hj := congrFun hR j
  simpa using hj

/-- Retain the full joint differential certificate rather than discarding
the incidence component when passing to the restricted tangent. -/
theorem adjacent_joint_tangent_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective ((concreteQuotientMap typ x s).comp
        (rowEmbedding (blockWidth (typ s)) i))) ∧
      Function.Surjective (actualJointDifferential
        (fun t => blockWidth (typ t))
        (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
        (concreteQuotientMap typ x)
        (fun s j u => coordX x s j.val u.val)
        (fun s j v => coordY x s j.val v.val)
        (concreteMarkedSpace typ x)) ∧
      Function.Surjective ((concreteMarkedDifferential typ x).domRestrict
        (concreteIncidence typ x).ker) := by
  obtain ⟨x,hd,hi,hj⟩ := adjacent_geometric_witness typ q ht
  refine ⟨x,hd,hi,hj,?_⟩
  apply marked_direction_in_incidence_kernel
  exact hj

end RectangularH3.ElevenCore
