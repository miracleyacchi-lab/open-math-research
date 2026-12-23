import PaperEnlargedSupport1405
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.PaperPencil
open Module LinearMap
noncomputable section
variable {W X : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The exact rank loss in V24 7.58 (48).  It compares the
movements of the same P₀≤Z on one parameter space and does not
assume an independent motion of Z. The explicit compatibility
premise must come from a simultaneous kernel/flag jet. -/
theorem paper_enlarged_movement_loss1405
    (P Z : Submodule ℂ W) (hle : P≤Z)
    (D₀ : X→ₗ[ℂ] (P→ₗ[ℂ] W ⧸ P))
    (DZ : X→ₗ[ℂ] (Z→ₗ[ℂ] W ⧸ Z))
    (hSame : ∀ x u,
      (P.mapQ Z (LinearMap.id : W→ₗ[ℂ] W) hle) (D₀ x u)=DZ x (Submodule.inclusion hle u)) :
    finrank ℂ (LinearMap.range D₀)≤
      finrank ℂ (LinearMap.range DZ)+finrank ℂ P*(finrank ℂ Z-finrank ℂ P) := by
  classical
  let q := P.mapQ Z (LinearMap.id : W→ₗ[ℂ] W) hle
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨v,rfl⟩ := Z.mkQ_surjective z
    exact ⟨P.mkQ v,rfl⟩
  have hqd := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq,finrank_top] at hqd
  have hP := Submodule.finrank_quotient_add_finrank P
  have hZ := Submodule.finrank_quotient_add_finrank Z
  have hqK : finrank ℂ (LinearMap.ker q)=finrank ℂ Z-finrank ℂ P := by omega
  let M := LinearMap.range D₀
  let J := LinearMap.range DZ
  let read : M→ₗ[ℂ] (P→ₗ[ℂ] W ⧸ Z) := {
    toFun u := q.comp u.val
    map_add' := by intro u v; ext e; simp
    map_smul' := by intro c u; ext e; simp }
  let rest : J→ₗ[ℂ] (P→ₗ[ℂ] W ⧸ Z) := {
    toFun u := u.val.comp (Submodule.inclusion hle)
    map_add' := by intro u v; ext e; simp
    map_smul' := by intro c u; ext e; simp }
  have hR : LinearMap.range read≤LinearMap.range rest := by
    rintro _ ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
    refine ⟨⟨DZ x,⟨x,rfl⟩⟩,?_⟩
    ext v
    exact (hSame x v).symm
  have hr := (Submodule.finrank_mono hR).trans (LinearMap.finrank_range_le rest)
  let N := LinearMap.ker read
  let b := Module.finBasis ℂ P
  let test : N→ₗ[ℂ] (Fin (finrank ℂ P)→LinearMap.ker q) :=
    LinearMap.pi fun j =>
      (((LinearMap.applyₗ (b j)).comp M.subtype).comp N.subtype).codRestrict
        (LinearMap.ker q) (fun u => by
          have h := LinearMap.mem_ker.mp u.property
          exact LinearMap.mem_ker.mpr (congrArg (fun f : P→ₗ[ℂ] W ⧸ Z => f (b j)) h))
  have hi : Function.Injective test := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply b.ext
    intro j
    exact congrArg (fun f => (f j).val) h
  have hN := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hN
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hqK] at hN
  have hd := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥M) (V₂:=(P→ₗ[ℂ] W ⧸ Z)) read
  change finrank ℂ (LinearMap.range read)≤finrank ℂ (LinearMap.range DZ) at hr
  change finrank ℂ (LinearMap.ker read)≤finrank ℂ P*(finrank ℂ Z-finrank ℂ P) at hN
  change finrank ℂ M≤_
  omega

/-- Actual (48) lower count from the original P₀ movement lower
bound. The enlarged dimension is allowed to exceed c. -/
theorem paper_enlarged_D_bound1405
    (P Z : Submodule ℂ W) (hle : P≤Z)
    (D₀ : X→ₗ[ℂ] (P→ₗ[ℂ] W ⧸ P))
    (DZ : X→ₗ[ℂ] (Z→ₗ[ℂ] W ⧸ Z))
    (hSame : ∀ x u,
      (P.mapQ Z (LinearMap.id : W→ₗ[ℂ] W) hle) (D₀ x u)=DZ x (Submodule.inclusion hle u))
    (r c w : ℕ) (hpC : finrank ℂ P≤c)
    (hD0 : 1+r*w≤finrank ℂ (LinearMap.range D₀)+c*finrank ℂ P) :
    1+r*w≤finrank ℂ (LinearMap.range DZ)+c*finrank ℂ Z := by
  have hLoss := paper_enlarged_movement_loss1405 P Z hle D₀ DZ hSame
  have hleDim := Submodule.finrank_mono hle
  have hMul := Nat.mul_le_mul_right (finrank ℂ Z-finrank ℂ P) hpC
  have hSum : c*finrank ℂ P+c*(finrank ℂ Z-finrank ℂ P)=c*finrank ℂ Z := by
    rw [←Nat.mul_add,Nat.add_sub_of_le hleDim]
  omega

#print axioms paper_enlarged_movement_loss1405
#print axioms paper_enlarged_D_bound1405
end
end RectangularH3.PaperPencil
