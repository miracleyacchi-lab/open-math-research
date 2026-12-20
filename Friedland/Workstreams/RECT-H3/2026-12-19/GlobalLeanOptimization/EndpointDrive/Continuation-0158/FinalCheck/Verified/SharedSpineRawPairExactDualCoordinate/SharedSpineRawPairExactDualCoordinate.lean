import SharedSpineSchubertRawPairPivot
import SharedSpineContactCancel
import Mathlib.LinearAlgebra.Dual.Basis

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

noncomputable def rawPairFlatten {K : Type*} [Field K] {a b : ℕ} :
    (Fin a → Fin b → K) ≃ₗ[K] (Fin a × Fin b → K) where
  toFun v := fun ij => v ij.1 ij.2
  invFun v := fun i j => v (i,j)
  left_inv v := rfl
  right_inv v := by funext ⟨i,j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rawPairDualCoordinate {K : Type*} [Field K] {a b : ℕ} :
    Dual K (Fin a → Fin b → K) ≃ₗ[K] (Fin a × Fin b → K) :=
  ((Pi.basisFun K (Fin a × Fin b)).map
      (rawPairFlatten (K := K) (a := a) (b := b)).symm).dualBasis.equivFun

theorem rawPairDualCoordinate_pairing {K : Type*} [Field K] {a b : ℕ}
    (φ : Dual K (Fin a → Fin b → K)) (v : Fin a → Fin b → K) :
    φ v = ∑ ij : Fin a × Fin b, v ij.1 ij.2 * rawPairDualCoordinate φ ij := by
  classical
  let E := rawPairFlatten (K := K) (a := a) (b := b)
  let B := (Pi.basisFun K (Fin a × Fin b)).map E.symm
  have h : ∑ ij, v ij.1 ij.2 • B ij = v := by
    apply E.injective
    simp only [map_sum,map_smul,B,Basis.map_apply,E.apply_symm_apply]
    exact (Pi.basisFun K (Fin a × Fin b)).sum_repr (E v)
  conv_lhs => rw [← h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [map_smul]
  change v ij.1 ij.2 * φ (B ij) = _
  rw [rawPairDualCoordinate, Basis.dualBasis_equivFun]

/-- The literal matrix's coordinate kernel is exactly the image of the
original joint radial/pair annihilator under the standard dual pairing. -/
theorem rawPairNormalConstraint_exact_dual_coordinates {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) :
    let R := radialSpan x y
    let T := LinearMap.range (pairDLinear (x s) (y s))
    LinearMap.ker (rawPairNormalConstraint x y s).mulVecLin =
      ((R ⊔ T).dualAnnihilator).map rawPairDualCoordinate.toLinearMap := by
  classical
  let R := radialSpan x y
  let T := LinearMap.range (pairDLinear (x s) (y s))
  let e := rawPairDualCoordinate (K := ℂ) (a := a) (b := b)
  ext F
  obtain ⟨φ,rfl⟩ := e.surjective F
  constructor
  · intro h
    have hz := LinearMap.mem_ker.mp h
    change rawPairNormalConstraint x y s *ᵥ e φ = 0 at hz
    obtain ⟨hR,hT⟩ := (rawPairNormalConstraint_kernel_literal x y s (e φ)).mp hz
    refine ⟨φ,?_,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have hK : R ⊔ T ≤ LinearMap.ker φ := by
      apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        apply LinearMap.mem_ker.mpr
        rw [rawPairDualCoordinate_pairing]
        exact hR j
      · rintro _ ⟨ρ,rfl⟩
        apply LinearMap.mem_ker.mpr
        rw [rawPairDualCoordinate_pairing]
        exact hT ρ.1 ρ.2
    exact LinearMap.mem_ker.mp (hK hv)
  · rintro ⟨ψ,hψ,hEq⟩
    have hφ : ψ = φ := e.injective hEq
    subst ψ
    apply LinearMap.mem_ker.mpr
    change rawPairNormalConstraint x y s *ᵥ e φ = 0
    apply (rawPairNormalConstraint_kernel_literal x y s (e φ)).mpr
    constructor
    · intro j
      have hj : radial (x j) (y j) ∈ R := Submodule.subset_span ⟨j,rfl⟩
      change (∑ ij : Fin a × Fin b, radial (x j) (y j) ij.1 ij.2 * rawPairDualCoordinate φ ij) = 0
      rw [← rawPairDualCoordinate_pairing]
      exact (Submodule.mem_dualAnnihilator _).mp hψ _ ((show R ≤ R ⊔ T from le_sup_left) hj)
    · intro u v
      have hz : pairD (x s) u (y s) v ∈ T := ⟨(u,v),rfl⟩
      change (∑ ij : Fin a × Fin b, pairD (x s) u (y s) v ij.1 ij.2 * rawPairDualCoordinate φ ij) = 0
      rw [← rawPairDualCoordinate_pairing]
      exact (Submodule.mem_dualAnnihilator _).mp hψ _ ((show T ≤ R ⊔ T from le_sup_right) hz)

#print axioms rawPairNormalConstraint_exact_dual_coordinates
end RectangularH3.SharedSpine.Literal
