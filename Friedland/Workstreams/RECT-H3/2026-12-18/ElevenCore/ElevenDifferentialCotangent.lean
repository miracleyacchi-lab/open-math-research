import ElevenRowAnnihilator

namespace RectangularH3.ElevenCore

open scoped BigOperators

/-- For a single block, the actual joint differential annihilator
satisfies all five certificate equations. -/
theorem joint_diagonal_cotangent {I : Type*} [DecidableEq I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : I) (n h : ℕ) (x : ProductVariable I → ℂ)
    (F : Ambient n →ₗ[ℂ] V)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin (8*n-h) → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin n → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (hr : ∀ j : Fin (8*n-h), F (pureCoordinates
      (fun u => coordX x s j.val u.val)
      (fun v => coordY x s j.val v.val)) = 0)
    (hp : ∀ i v, P i (F (rowEmbedding n i v)) = 0)
    (ha : ∀ d : JointVariation n (8*n-h) V,
      (∑ j, β j ((jointDifferential F
        (fun j u => coordX x s j.val u.val)
        (fun j v => coordY x s j.val v.val) P d).1 j)) +
      γ (jointDifferential F
        (fun j u => coordX x s j.val u.val)
        (fun j v => coordY x s j.val v.val) P d).2 = 0) :
    CotangentBlock s s n h n h x
      (fun p => pullbackCoordinates F (β p.1) p.2) := by
  let a : Fin (8*n-h) → Fin 8 → ℂ := fun j u => coordX x s j.val u.val
  let b : Fin (8*n-h) → Fin n → ℂ := fun j v => coordY x s j.val v.val
  have hv := joint_annihilator_products F a b P β γ ha
  have hg := joint_annihilator_map F a b P β γ ha
  apply quotient_all_cotangent s s n h n h x F β hr
  · intro j v
    exact (hv j).2 v
  · intro _ j u
    exact (hv j).1 u
  · intro w i v
    exact joint_marked_covector a b P β γ hg i w
      (F (rowEmbedding n i v)) (hp i v)
  · intro w i
    exact joint_unmarked_covector a b P β γ hg
      ⟨6+i.val,by omega⟩ (by simp) w

/-- Once the certificate kernel is trivial, surjectivity of the quotient
map eliminates every incidence covector. -/
theorem diagonal_incidence_covectors_zero {I : Type*} [DecidableEq I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : I) (n h : ℕ) (x : ProductVariable I → ℂ)
    (F : Ambient n →ₗ[ℂ] V) (hF : Function.Surjective F)
    (β : Fin (8*n-h) → V →ₗ[ℂ] ℂ)
    (hk : ∀ z : Unknown n h n → ℂ,
      CotangentBlock s s n h n h x z → z = 0)
    (hc : CotangentBlock s s n h n h x
      (fun p => pullbackCoordinates F (β p.1) p.2)) :
    β = 0 := by
  have hz := hk _ hc
  funext j
  apply pullback_zero_of_surjective F hF
  funext p
  exact congrFun hz (j,p)

#print axioms joint_diagonal_cotangent
#print axioms diagonal_incidence_covectors_zero

end RectangularH3.ElevenCore
