import ElevenDifferentialCotangent

namespace RectangularH3.ElevenCore

open scoped BigOperators

/-- Cross-block variations send source ambient coordinates into the
target quotient. Only variations of the second product factor can
move a source product into a distinct target column block. -/
theorem cross_block_cotangent {I : Type*} [DecidableEq I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s t : I) (hst : s ≠ t) (n h m k : ℕ)
    (x : ProductVariable I → ℂ)
    (F : Ambient m →ₗ[ℂ] V)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin (8*n-h) → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin n → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (hr : ∀ l : Fin (8*m-k), F (pureCoordinates
      (fun u => coordX x t l.val u.val)
      (fun v => coordY x t l.val v.val)) = 0)
    (hp : ∀ i v, P i (F (rowEmbedding m i v)) = 0)
    (hv : ∀ j v, β j (F (pureCoordinates
      (fun u => coordX x s j.val u.val) v)) = 0)
    (hg : ∀ G : Ambient n →ₗ[ℂ] V,
      (∑ j : Fin (8*n-h), β j (G (pureCoordinates
        (fun u => coordX x s j.val u.val)
        (fun w => coordY x s j.val w.val)))) +
      γ (fun i => (P i).comp (G.comp (rowEmbedding n i))) = 0) :
    CotangentBlock s t n h m k x
      (fun p => pullbackCoordinates F (β p.1) p.2) := by
  let a : Fin (8*n-h) → Fin 8 → ℂ := fun j u => coordX x s j.val u.val
  let b : Fin (8*n-h) → Fin n → ℂ := fun j w => coordY x s j.val w.val
  apply quotient_all_cotangent s t n h m k x F β hr hv
  · intro he
    exact (hst he).elim
  · intro w i v
    exact joint_marked_covector a b P β γ hg i w
      (F (rowEmbedding m i v)) (hp i v)
  · intro w i
    exact joint_unmarked_covector a b P β γ hg
      ⟨6+i.val,by omega⟩ (by simp) w

/-- A single global coefficient family vanishes once the diagonal and
cross-block equations have been derived. -/
theorem all_block_pullbacks_zero {I : Type*} [DecidableEq I]
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hk : ∀ z : GlobalUnknown typ → ℂ,
      globalBlockOperator typ x z = 0 → z = 0)
    (z : GlobalUnknown typ → ℂ)
    (hd : ∀ s, CotangentBlock s s (blockWidth (typ s))
      (blockHeight (typ s)) (blockWidth (typ s)) (blockHeight (typ s))
      x (fun p => z ⟨s,s,p⟩))
    (ho : ∀ s t, s ≠ t → CotangentBlock s t (blockWidth (typ s))
      (blockHeight (typ s)) (blockWidth (typ t)) (blockHeight (typ t))
      x (fun p => z ⟨s,t,p⟩)) : z = 0 := by
  apply hk
  funext r
  have hc : CotangentBlock r.1 r.2.1 (blockWidth (typ r.1))
      (blockHeight (typ r.1)) (blockWidth (typ r.2.1))
      (blockHeight (typ r.2.1)) x (fun p => z ⟨r.1,r.2.1,p⟩) := by
    rcases r with ⟨s,t,p⟩
    by_cases he : s = t
    · subst t
      exact hd s
    · exact ho s t he
  exact congrFun (cotangentBlock_matrix_zero _ _ _ _ _ _ x _ hc) r.2.2

#print axioms cross_block_cotangent
#print axioms all_block_pullbacks_zero

end RectangularH3.ElevenCore
