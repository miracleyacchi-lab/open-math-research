import SharedSpineAffinePrimalReadback
import Mathlib.LinearAlgebra.Dual.Basis

namespace RectangularH3.SharedSpine
open Matrix Module LinearMap
variable {K D B : Type} [Field K] [Fintype D] [DecidableEq D] [DecidableEq B]
variable {b₀ k f d : ℕ}

noncomputable def scalarFullCoordinateSplit :
    (ReserveY b₀ k ⊕ D → K) ≃ₗ[K] (((Fin b₀ → K) × (D → K)) × (Fin k → K)) :=
  let e₁ := LinearEquiv.sumArrowLequivProdArrow (ReserveY b₀ k) D K K
  let e₂ := LinearEquiv.sumArrowLequivProdArrow (Fin b₀) (Fin k) K K
  let Y₀ := Fin b₀ → K
  let J := Fin k → K
  let W := D → K
  e₁ ≪≫ₗ e₂.prodCongr (LinearEquiv.refl K W) ≪≫ₗ
    LinearEquiv.prodAssoc K Y₀ J W ≪≫ₗ
    (LinearEquiv.refl K Y₀).prodCongr (LinearEquiv.prodComm K J W) ≪≫ₗ
    (LinearEquiv.prodAssoc K Y₀ W J).symm

noncomputable def scalarFullNormalGraphColumn (hfd : f ≤ d) (batch : Fin k → B)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K) (L : Fin k → Matrix (Fin k) (Fin f) K)
    (i : Fin k) (l : Fin f) : Dual K ((((Fin b₀ → K) × (D → K))) × (Fin k → K)) :=
  ((∑ j : Fin b₀, H i (.inl j) (Fin.castLE hfd l) • (LinearMap.proj j : (Fin b₀ → K) →ₗ[K] K)).coprod
    (∑ j : D, H i (.inr j) (Fin.castLE hfd l) • (LinearMap.proj j : (D → K) →ₗ[K] K))).coprod
    (∑ j : Fin k, (if batch j = batch i then 0 else L i j l) • (LinearMap.proj j : (Fin k → K) →ₗ[K] K))

/-- The physical quotient coordinate basis calibrates the old numerical
fullNormalAffineFrame exactly, including the same N on all labels and
the omitted own scalar tails. This gives the readback equation for Q,
not just a subspace or dimension comparison. -/
theorem scalar_full_normal_graph_old_Q_coordinates
    (hfd : f ≤ d) (batch : Fin k → B)
    (N : Matrix (ReserveY b₀ k) (ReserveY b₀ k) K) (hN : IsUnit N)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K)
    (L : Fin k → Matrix (Fin k) (Fin f) K) :
    ∃ C : Dual K (((Fin b₀ → K) × (D → K)) × (Fin k → K)) ≃ₗ[K] (ReserveY b₀ k ⊕ D → K),
      ∀ i j l, C (scalarFullNormalGraphColumn hfd batch H L i l) j =
        fullNormalAffineFrame b₀ k f d hfd batch N H L i j l := by
  classical
  let U := ReserveY b₀ k
  let E := U ⊕ D
  let W := (((Fin b₀ → K) × (D → K)) × (Fin k → K))
  have hu : IsUnit Nᵀ.det := by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det N).mp hN
  let M := Nᵀ.toLinearEquiv' (Matrix.invertibleOfIsUnitDet Nᵀ hu)
  let e := LinearEquiv.sumArrowLequivProdArrow U D K K
  let Lp : (E → K) ≃ₗ[K] W :=
    e ≪≫ₗ M.prodCongr (LinearEquiv.refl K (D → K)) ≪≫ₗ e.symm ≪≫ₗ scalarFullCoordinateSplit
  let b := (Pi.basisFun K E).map Lp
  refine ⟨b.dualBasis.equivFun,?_⟩
  intro i j l
  rw [Basis.dualBasis_equivFun]
  change (scalarFullNormalGraphColumn hfd batch H L i l) (b j) = _
  have hb : b j = Lp (Pi.single j 1) := by simp [b,Pi.basisFun_apply]
  rw [hb]
  let c : U → K := fun z => z.elim
    (fun a => H i (.inl a) (Fin.castLE hfd l))
    (fun a => if batch i = batch a then 0 else L i a l)
  have hcal (v : E → K) :
      scalarFullNormalGraphColumn hfd batch H L i l (Lp v) =
        c ⬝ᵥ (Nᵀ *ᵥ (fun a : U => v (.inl a))) +
        (fun z : D => H i (.inr z) (Fin.castLE hfd l)) ⬝ᵥ (fun z : D => v (.inr z)) := by
    simp only [Lp,scalarFullCoordinateSplit,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply]
    change scalarFullNormalGraphColumn hfd batch H L i l
      ((fun a : Fin b₀ => (Nᵀ *ᵥ (fun a : U => v (.inl a))) (.inl a),fun z : D => v (.inr z)),
        fun a : Fin k => (Nᵀ *ᵥ (fun a : U => v (.inl a))) (.inr a)) = _
    simp only [scalarFullNormalGraphColumn,LinearMap.coprod_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply,smul_eq_mul,dotProduct]
    let w := Nᵀ *ᵥ (fun a : U => v (.inl a))
    have hsplit : (∑ a : U, c a * w a) =
        (∑ a : Fin b₀, H i (.inl a) (Fin.castLE hfd l) * w (.inl a)) +
        ∑ a : Fin k, (if batch a = batch i then 0 else L i a l) * w (.inr a) := by
      change (∑ a : Fin b₀ ⊕ Fin k, c a * w a) = _
      rw [Fintype.sum_sum_type]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      change (if batch i = batch a then 0 else L i a l) * w (.inr a) =
        (if batch a = batch i then 0 else L i a l) * w (.inr a)
      by_cases ha : batch a = batch i
      · rw [if_pos ha,if_pos ha.symm]
      · rw [if_neg ha,if_neg (Ne.symm ha)]
    rw [hsplit]
    abel
  rw [hcal, dotProduct_transpose_mulVec]
  cases j with
  | inl j =>
    have h1 : (fun a : U => (Pi.single (.inl j : E) (1 : K) : E → K) (.inl a)) = Pi.single j 1 := by
      funext a
      by_cases h : a = j
      · subst a; simp
      · have hh : (Sum.inl a : E) ≠ Sum.inl j := fun h' => h (Sum.inl.inj h')
        rw [Pi.single_eq_of_ne hh,Pi.single_eq_of_ne h]
    have h2 : (fun a : D => (Pi.single (.inl j : E) (1 : K) : E → K) (.inr a)) = 0 := by
      funext a
      simp
    rw [h1,h2,dotProduct_zero,add_zero]
    change Pi.single j 1 ⬝ᵥ (N *ᵥ c) = (N *ᵥ c) j
    simp
  | inr j =>
    have h1 : (fun a : U => (Pi.single (.inr j : E) (1 : K) : E → K) (.inl a)) = 0 := by
      funext a
      simp
    have h2 : (fun a : D => (Pi.single (.inr j : E) (1 : K) : E → K) (.inr a)) = Pi.single j 1 := by
      funext a
      by_cases h : a = j
      · subst a; simp
      · have hh : (Sum.inr a : E) ≠ Sum.inr j := fun h' => h (Sum.inr.inj h')
        rw [Pi.single_eq_of_ne hh,Pi.single_eq_of_ne h]
    rw [h1,h2,zero_dotProduct,zero_add]
    change (fun z : D => H i (.inr z) (Fin.castLE hfd l)) ⬝ᵥ Pi.single j 1 = H i (.inr j) (Fin.castLE hfd l)
    simp

#print axioms scalar_full_normal_graph_old_Q_coordinates
end RectangularH3.SharedSpine
