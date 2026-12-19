import CoreFanContactKernelJet404

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective
noncomputable section
variable {I J : Type*} [Fintype J]

def contactCoeffCol405 (k : ℕ) : Matrix J Unit (Polynomial ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun U := (pCoeff k U).col ()
  map_add' U V := by funext j; exact Polynomial.coeff_add _ _ _
  map_smul' c U := by
    funext j
    change (c • U j ()).coeff k = c * (U j ()).coeff k
    rw [Polynomial.coeff_smul]
    rfl

/-- The whole moving contact kernel has one linear normal derivative.
Sections in any smaller moving kernel may be used to evaluate it,
provided they also solve the original kernel equations. -/
theorem contact_kernel_linear_jet405
    (A : Matrix I J (Polynomial ℂ))
    (hExtend : ∀ z ∈ ker (atParam A 0).mulVecLin,
      ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧ A*V=0) :
    let Z := ker (atParam A 0).mulVecLin
    ∃ d : Z →ₗ[ℂ] ((J → ℂ) ⧸ Z),
      ∀ (z : Z) (V : Matrix J Unit (Polynomial ℂ)),
        (atParam V 0).col ()=z.val → A*V=0 →
        d z=Z.mkQ ((pCoeff 1 V).col ()) := by
  dsimp only
  classical
  let Z := ker (atParam A 0).mulVecLin
  let b := Module.finBasis ℂ Z
  choose S hSeed hKernel using fun i => hExtend (b i).val (b i).property
  let E : Z →ₗ[ℂ] Matrix J Unit (Polynomial ℂ) := b.constr ℂ S
  have hb i : E (b i) = S i := b.constr_basis ℂ S i
  let act : Matrix J Unit (Polynomial ℂ) →ₗ[ℂ] Matrix I Unit (Polynomial ℂ) :=
    { toFun := fun V => A*V
      map_add' _ _ := Matrix.mul_add _ _ _
      map_smul' _ _ := Matrix.mul_smul _ _ _ }
  have hEK : act.comp E = 0 := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,hb,LinearMap.zero_apply]
    exact hKernel i
  have hE0 : (contactCoeffCol405 0).comp E=Z.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,hb]
    change (pCoeff 0 (S i)).col ()=(b i).val
    rw [coeff_zero_matrix132]
    exact hSeed i
  refine ⟨Z.mkQ.comp ((contactCoeffCol405 1).comp E),fun z V hV hAV => ?_⟩
  have hEZ : A*(E z)=0 := LinearMap.congr_fun hEK z
  have hESeed : atParam (E z) 0=atParam V 0 := by
    apply Matrix.ext
    intro j u
    cases u
    have h := LinearMap.congr_fun hE0 z
    change (pCoeff 0 (E z)).col ()=z.val at h
    rw [coeff_zero_matrix132,← hV] at h
    exact congrFun h j
  exact contact_kernel_jet_unique404 A (E z) V hEZ hAV hESeed

#print axioms contact_kernel_linear_jet405
end
end RectangularH3.FortyEight.SmallWide
