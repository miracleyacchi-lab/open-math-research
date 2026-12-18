import ElevenJointRestriction

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

theorem global_cotangent_equations
    (n h : I → ℕ) (x : ProductVariable I → ℂ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (β : ∀ s, Fin (8*n s-h s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : MarkedOutput (V := V) n →ₗ[ℂ] ℂ)
    (hr : ∀ t (l : Fin (8*n t-h t)), F t (pureCoordinates
      (fun u => coordX x t l.val u.val)
      (fun v => coordY x t l.val v.val)) = 0)
    (hp : ∀ t i v, P t i (F t (rowEmbedding (n t) i v)) = 0)
    (hx : ∀ s t j v,
      restrictedCovector (fun s => 8*n s-h s) β s t j
        (F t (pureCoordinates (fun u => coordX x s j.val u.val) v)) = 0)
    (hy : ∀ s j u,
      restrictedCovector (fun s => 8*n s-h s) β s s j
        (F s (pureCoordinates u (fun v => coordY x s j.val v.val))) = 0)
    (hg : ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j : Fin (8*n s-h s), β s j (G (blockInsert n s
        (pureCoordinates (fun u => coordX x s j.val u.val)
          (fun v => coordY x s j.val v.val))))) +
      γ (globalMarked n P G) = 0) :
    ∀ s t, CotangentBlock s t (n s) (h s) (n t) (h t) x
      (fun p => pullbackCoordinates (F t)
        (restrictedCovector (fun s => 8*n s-h s) β s t p.1) p.2) := by
  intro s t
  let a : ∀ s, Fin (8*n s-h s) → Fin 8 → ℂ :=
    fun s j u => coordX x s j.val u.val
  let b : ∀ s, Fin (8*n s-h s) → Fin (n s) → ℂ :=
    fun s j v => coordY x s j.val v.val
  have hg' := joint_global_restrict n (fun s => 8*n s-h s) a b P β γ hg s t
  apply quotient_all_cotangent s t (n s) (h s) (n t) (h t) x
    (F t) (restrictedCovector (fun s => 8*n s-h s) β s t) (hr t) (hx s t)
  · intro he
    subst t
    exact hy s
  · intro w i v
    exact joint_marked_covector (a s) (b s) (P t)
      (restrictedCovector (fun s => 8*n s-h s) β s t)
      (restrictedMarkedCovector n γ s t) hg' i w
      (F t (rowEmbedding (n t) i v)) (hp t i v)
  · intro w i
    exact joint_global_unmarked n (fun s => 8*n s-h s) a b P β γ hg s t
      ⟨6+i.val,by omega⟩ (by simp) w

#print axioms global_cotangent_equations

end RectangularH3.ElevenCore
