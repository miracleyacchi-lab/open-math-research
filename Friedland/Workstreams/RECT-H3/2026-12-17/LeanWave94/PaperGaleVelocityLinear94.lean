import PaperGaleSelectedDensity94
import PaperSupportVelocityRank93
import PaperChartVelocityMatrix94

/-! The coefficient formula in the actual Gale pivot chart is a
linear map on the supported label lifts, not an extra velocity space. -/
namespace RectangularH3.Paper
open Matrix Polynomial Module
open scoped Matrix Polynomial BigOperators
variable {K E I H P R F : Type} [Field K]
    [Fintype I] [Fintype P] [DecidableEq P]

noncomputable def actualGaleChartVelocity94
    (L : I → Submodule K (E → K)) (S : Submodule K (E → K)) (G : Matrix H I K)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I) (A : Matrix P P K) (C₀ : Matrix R P K) :
    galeSupported83 G S L →ₗ[K] Matrix R P K := by
  let top : galeSupported83 G S L →ₗ[K] Matrix P P K :=
    { toFun := fun w i j => (w.val (q (.inl j)) : E → K) (e (.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bottom : galeSupported83 G S L →ₗ[K] Matrix R P K :=
    { toFun := fun w i j => (w.val (q (.inl j)) : E → K) (e (.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : Matrix P P K →ₗ[K] Matrix R P K :=
    { toFun := fun X => C₀*X
      map_add' := fun X Y => Matrix.mul_add C₀ X Y
      map_smul' := fun a X => Matrix.mul_smul C₀ a X }
  exact (support_expand93 A⁻¹).comp (bottom-T.comp top)

theorem actual_gale_chart_formula94
    (L : I → Submodule K (E → K)) (S : Submodule K (E → K)) (G : Matrix H I K)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I) (A : Matrix P P K) (C₀ : Matrix R P K)
    (w : galeSupported83 G S L) :
    actualGaleChartVelocity94 L S G e q A C₀ w =
      let U := (galeSupport92 w.val).submatrix e q
      (U.toBlocks₂₁-C₀*U.toBlocks₁₁)*A⁻¹ := rfl

#print axioms actual_gale_chart_formula94
end RectangularH3.Paper
