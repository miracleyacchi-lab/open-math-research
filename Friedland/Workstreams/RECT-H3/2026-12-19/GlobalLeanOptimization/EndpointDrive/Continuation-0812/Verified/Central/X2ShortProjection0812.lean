import X2QuarticPhysicalRow0245
namespace RectangularH3.X2
noncomputable section
open Matrix G29OneTarget LinearMap
open scoped TensorProduct
variable {a b c : ℕ}
variable {I J : Fin a→Type}
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]

def shortPairCoordinates0812 (I J : Type) [Fintype I] [Fintype J] :
    (I→ℂ) ⊗[ℂ] (J→ℂ) ≃ₗ[ℂ] (I×J→ℂ) :=
  ((Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ J)).equivFun

theorem short_pair_coordinates_tmul0812 {I J : Type} [Fintype I] [Fintype J]
    (y : I→ℂ) (z : J→ℂ) (p : I×J) :
    shortPairCoordinates0812 I J (y⊗ₜ[ℂ]z) p=y p.1*z p.2 := by
  classical
  rcases p with ⟨i,j⟩
  simp [shortPairCoordinates0812, Module.Basis.equivFun_apply,smul_eq_mul,mul_comm]

def shortProjection0812 (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ)) :
    (TensorIndex a b c→ℂ)→ₗ[ℂ] ((Σg,I g×J g)→ℂ) where
  toFun f q := shortPairCoordinates0812 (I q.1) (J q.1) (quarticPhysicalRead0245 q.1 (P q.1) (Z q.1) f) q.2
  map_add' f h := by funext q; simp
  map_smul' k f := by funext q; simp

theorem short_projection_pure0812
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (x : Fin a→ℂ) (y : Fin b→ℂ) (z : Fin c→ℂ) (g : Fin a) (ij : I g×J g) :
    shortProjection0812 P Z (pureCyclic2258 x y z) ⟨g,ij⟩ =
      x g * P g y ij.1 * Z g z ij.2 := by
  change shortPairCoordinates0812 (I g) (J g) _ ij=_
  rw [quartic_physical_read_pure_0245,map_smul,Pi.smul_apply,smul_eq_mul,short_pair_coordinates_tmul0812]
  ring

def shortHeadInsert0812 (g : Fin a) : (Fin b→ℂ)⊗[ℂ](Fin c→ℂ)→ₗ[ℂ](TensorIndex a b c→ℂ) where
  toFun t p := (Pi.single g (1:ℂ) : Fin a→ℂ) p.1 * physicalPairCoordinates2320 b c t (p.2.1,p.2.2)
  map_add' x y := by funext p; simp [mul_add]
  map_smul' k x := by funext p; simp [mul_left_comm]

theorem short_head_insert_pure0812 (g : Fin a) (y : Fin b→ℂ) (z : Fin c→ℂ) :
    shortHeadInsert0812 g (y⊗ₜ[ℂ]z)=pureCyclic2258 (Pi.single g 1) y z := by
  ext p
  change _ * physicalPairCoordinates2320 b c (y⊗ₜ[ℂ]z) _ = _
  rw [physical_pair_coordinates_tmul2320]
  simp only [pureCyclic2258]
  ring

theorem short_head_insert_reconstruct0812 (f : TensorIndex a b c→ℂ) :
    (∑ g,shortHeadInsert0812 g ((physicalPairCoordinates2320 b c).symm (quarticNativeRow0245 g f))) = f := by
  classical
  funext p
  rw [Finset.sum_apply]
  change (∑ g,(Pi.single g (1:ℂ) : Fin a→ℂ) p.1 *
    physicalPairCoordinates2320 b c ((physicalPairCoordinates2320 b c).symm (quarticNativeRow0245 g f)) (p.2.1,p.2.2)) = f p
  simp only [LinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [quarticNativeRow0245]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Kernel of the actual shared row map is covered whenever each physical
row owns both true tensor strips. This is applied only at θ=ρ=0. -/
theorem short_projection_kernel_of_strips0812
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (hP : ∀g, Function.Surjective (P g)) (hZ : ∀g, Function.Surjective (Z g))
    (S : Submodule ℂ (TensorIndex a b c→ℂ))
    (hY : ∀g y, y∈(P g).ker→∀z,pureCyclic2258 (Pi.single g 1) y z ∈ S)
    (hW : ∀g z, z∈(Z g).ker→∀y,pureCyclic2258 (Pi.single g 1) y z ∈ S) :
    (shortProjection0812 P Z).ker ≤ S := by
  classical
  intro f hf
  have h0 : shortProjection0812 P Z f = 0 := LinearMap.mem_ker.mp hf
  have hrow (g : Fin a) :
      (physicalPairCoordinates2320 b c).symm (quarticNativeRow0245 g f) ∈
        (TensorProduct.map (P g) (Z g)).ker := by
    apply LinearMap.mem_ker.mpr
    apply (shortPairCoordinates0812 (I g) (J g)).injective
    funext ij
    have hh := congrFun h0 ⟨g,ij⟩
    change shortPairCoordinates0812 (I g) (J g) (quarticPhysicalRead0245 g (P g) (Z g) f) ij=0 at hh
    simpa only [quarticPhysicalRead0245,LinearMap.comp_apply,LinearEquiv.coe_coe,map_zero,Pi.zero_apply] using hh
  rw [←short_head_insert_reconstruct0812 f]
  apply S.sum_mem
  intro g _
  have hh := tensor_head_contains_exact_ker2320 (P g) (Z g) (hP g) (hZ g) (S.comap (shortHeadInsert0812 g))
    (fun y hy z=>by change shortHeadInsert0812 g (y⊗ₜ[ℂ]z)∈S; rw [short_head_insert_pure0812]; exact hY g y hy z)
    (fun z hz y=>by change shortHeadInsert0812 g (y⊗ₜ[ℂ]z)∈S; rw [short_head_insert_pure0812]; exact hW g z hz y)
  exact hh (hrow g)
#print axioms short_pair_coordinates_tmul0812
#print axioms short_projection_pure0812
#print axioms short_head_insert_pure0812
#print axioms short_head_insert_reconstruct0812
#print axioms short_projection_kernel_of_strips0812
end
end RectangularH3.X2
