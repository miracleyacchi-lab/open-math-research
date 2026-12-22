import HigherActualJoinedRawCells1703Relink1328
import HigherActualMarkedTensorRoster1600Relink1328

namespace RectangularH3.LowDeficit
open Matrix LinearMap TensorProduct Module
open RectangularH3.FiveCorePoles.Cotangent RectangularH3.SharedSpine.Literal
open scoped TensorProduct

/-- The genuine marked basis of the joined original quotient gives its
raw radial kernel and exact normalized marks simultaneously, in precisely
the same map which evaluates the retained cells. -/
theorem higher_actual_joined_raw_roster1703
    {I J K : Type} {k : ℕ} [Fintype I] [Fintype J] [DecidableEq J]
    [DecidableEq (Fin k ⊕ I)]
    {a b E r : ℕ} (ex : Fin k ⊕ I ≃ Fin a) (ey : Fin k ⊕ J ≃ Fin b)
    (G : Fin k ⊕ I → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : Fin k ⊕ I → (Fin k → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hOnto : Function.Surjective (higher_t0_quotient G C))
    (B : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C)))
    (emb : Fin k ↪ K)
    (hMark : ∀ m, (B (emb m)).val =
      (0,thirdPureRow (Pi.single (.inl m) 1) (Pi.single m 1)))
    (hPure : ∀ t, ∃ (x : Fin k ⊕ I → ℂ) (u : J → ℂ) (y : Fin k → ℂ),
      (B t).val = (thirdPureRow x u,thirdPureRow x y))
    (hDim : r+E = a*b) :
    let Φ := higherActualJoinedRaw1703 ex ey G C
    Function.Surjective Φ ∧
      ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mk : Fin k ↪ Fin r),
        radialSpan x y = LinearMap.ker Φ ∧
        (∀ i, x (mk i) = Pi.single (ex (.inl i)) 1) ∧
        (∀ i, y (mk i) = Pi.single (ey (.inl i)) 1) := by
  classical
  let A := Fin k ⊕ I
  let Y := (J → ℂ) × (Fin k → ℂ)
  let e₁ := LinearEquiv.funCongrLeft ℂ ℂ ex.symm
  let e₂ := higherRawRight1703 ey
  let et := (TensorProduct.congr e₁ e₂).trans rectangularPairTensorEquiv
  let EJoin := higherJoinedTensor1552 (I:=A) (U:=J → ℂ) (Y:=Fin k → ℂ)
  let Q := higher_t0_quotient G C
  let Φ := higherActualJoinedRaw1703 ex ey G C
  have hΦ : Function.Surjective Φ := hOnto.comp (EJoin.surjective.comp et.symm.surjective)
  have hcA : Fintype.card A = a := (Fintype.card_congr ex).trans (Fintype.card_fin a)
  have hcY : Fintype.card J + k = b := by
    have h := Fintype.card_congr ey
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  have hDom : finrank ℂ ((A → J → ℂ) × (A → Fin k → ℂ)) = a*b := by
    rw [Module.finrank_prod]
    change finrank ℂ (Matrix A J ℂ) + finrank ℂ (Matrix A (Fin k) ℂ) = _
    simp only [Module.finrank_matrix,Module.finrank_self,Nat.mul_one,hcA,Fintype.card_fin,
      ← Nat.mul_add,hcY]
  have hR : finrank ℂ (LinearMap.ker Q) = r := by
    have hr := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hOnto,finrank_top,
      Module.finrank_pi,Fintype.card_fin,hDom] at hr
    omega
  obtain ⟨u,v,mk,hm,hK⟩ := higher_actual_marked_tensor_roster1600 G C B emb Sum.inl
    (fun j : Fin k => Pi.single j 1) hMark hPure hR
  have hx (s : A) : e₁ (Pi.single s 1) = Pi.single (ex s) 1 := by
    funext z
    change (Pi.single s 1 : A → ℂ) (ex.symm z) = _
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  have hy (j : Fin k) : e₂ (0,Pi.single j 1) = Pi.single (ey (.inl j)) 1 := by
    funext z
    obtain ⟨w,rfl⟩ := ey.surjective z
    rcases w with w|w <;> simp [e₂,higherRawRight1703,Pi.single_apply]
  refine ⟨hΦ,e₁ ∘ u,e₂ ∘ v,mk,?_,
    fun i => (congrArg e₁ (hm i).1).trans (hx _),
    fun i => (congrArg e₂ (hm i).2).trans (hy _)⟩
  have hh : (fun i => radial ((e₁ ∘ u) i) ((e₂ ∘ v) i)) =
      et ∘ (fun i => u i ⊗ₜ[ℂ] v i) := by
    funext i
    simp [et,rectangularPairTensorEquiv_tmul]
  change Submodule.span ℂ (Set.range (fun i => radial ((e₁ ∘ u) i) ((e₂ ∘ v) i))) =
      LinearMap.ker Φ
  rw [hh,Set.range_comp]
  change Submodule.span ℂ (et.toLinearMap '' Set.range (fun i => u i ⊗ₜ[ℂ] v i)) = _
  rw [← Submodule.map_span, hK]
  ext z
  constructor
  · rintro ⟨x,hx',rfl⟩
    apply LinearMap.mem_ker.mpr
    change Q (EJoin (et.symm (et x))) = 0
    rw [et.symm_apply_apply]
    exact LinearMap.mem_ker.mp hx'
  · intro hz
    exact ⟨et.symm z,hz,et.apply_symm_apply z⟩

#print axioms higher_actual_joined_raw_roster1703
end RectangularH3.LowDeficit
