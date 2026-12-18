import ElevenActualCotangent

namespace RectangularH3.ElevenCore

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_incidence_elimination
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (F : ∀ t, Ambient (blockWidth (typ t)) →ₗ[ℂ] V t)
    (hF : ∀ t, Function.Surjective (F t))
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (hr : ∀ t (j : Fin (8*blockWidth (typ t)-blockHeight (typ t))),
      F t (pureCoordinates (fun u => coordX x t j.val u.val)
        (fun v => coordY x t j.val v.val)) = 0)
    (hs : ∀ t i v, F t (rowEmbedding (blockWidth (typ t)) i v) ∈ S t i)
    (hk : ∀ z : GlobalUnknown typ → ℂ, globalBlockOperator typ x z = 0 → z = 0)
    (β : ∀ s, Fin (8*blockWidth (typ s)-blockHeight (typ s)) →
      (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : GlobalQuotientMarkedOutput (fun t => blockWidth (typ t)) S →ₗ[ℂ] ℂ)
    (ha : ∀ d : GlobalVariation (V := V) (fun t => blockWidth (typ t))
        (fun t => 8*blockWidth (typ t)-blockHeight (typ t)),
      (∑ s, ∑ j, β s j (globalIncidenceDifferential _ _ F
        (fun s j u => coordX x s j.val u.val)
        (fun s j v => coordY x s j.val v.val) d s j)) +
      γ (globalMarkedDifferential _ _ S d) = 0) :
    ∀ s j, β s j = 0 := by
  let n := fun t => blockWidth (typ t)
  let r := fun t => 8*n t-blockHeight (typ t)
  let a : ∀ s, Fin (r s) → Fin 8 → ℂ := fun s j u => coordX x s j.val u.val
  let b : ∀ s, Fin (r s) → Fin (n s) → ℂ := fun s j v => coordY x s j.val v.val
  obtain ⟨hx,hy⟩ := actual_annihilator_variations n r F a b S β γ ha
  have hg := actual_annihilator_map n r F a b S β γ ha
  apply global_incidence_covectors_zero typ x F hF β hk
  intro s t
  apply quotient_all_cotangent s t (n s) (blockHeight (typ s))
    (n t) (blockHeight (typ t)) x (F t) (restrictedCovector r β s t)
    (hr t) (hx s t)
  · intro he
    subst t
    exact hy s
  · intro w i v
    apply actual_row_identity n r a b S β γ hg s t
      (⟨i.val,by omega⟩ : Fin 8) w (F t (rowEmbedding (n t) i v))
    intro k he
    have hik : i = k := Fin.ext he
    subst k
    exact hs t i v
  · intro w i
    ext v
    have hh := actual_row_identity n r a b S β γ hg s t
      (⟨6+i.val,by omega⟩ : Fin 8) w v (by intro k he; omega)
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, a, b] using hh

#print axioms actual_incidence_elimination

end RectangularH3.ElevenCore
