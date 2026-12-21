import ThirdG7FixedCodeResidual2232
import ThirdG7CentrePairLifts2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] {m n p q u v : ℕ}

structure G7FullDonorBranch (d : MvPolynomial (Fin m) K) (I J : Type*) (n : ℕ) where
  D : MvPolynomial (Fin n) K
  G : Localization.Away d →+* Localization.Away D
  X : I → Localization.Away D
  Y : J → Localization.Away D

def G7FullDonorRead (d : MvPolynomial (Fin m) K) (B : G7FullDonorBranch d I J n)
    (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K) (y : J → K) : Prop :=
  ∃ (t : Fin n → K) (ht : eval t B.D ≠ 0),
    let f : Localization.Away B.D →ₐ[K] K := @g7PathEval K _ n B.D t ht
    f ∘ B.X = x ∧ f ∘ B.Y = y ∧ ∀ w, f (B.G w) = g7PathEval d z hz w

/-- Consume the residual formula, then restore the old centres and
the two original radical complements. No later choice of coefficients
is allowed: only the evaluation point depends on the raw donor. -/
theorem g7_full_literal_donor_from_residues
    (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d))
    (row : P ↪ I) (col : P ↪ J) (hN : IsUnit (N.submatrix row col).det)
    (U : Matrix P (Fin p) (Localization.Away d))
    (V : Matrix (Fin q) P (Localization.Away d))
    (iL : Fin p → P) (iR : Fin q → P)
    (C : G7ResidualPathData d P n)
    (ex : {i // i ∉ Set.range row} ≃ Fin u) (ey : {j // j ∉ Set.range col} ≃ Fin v) :
    ∃ B : G7FullDonorBranch d I J ((n+(p+q))+(u+v)),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K) (y : J → K),
        let f := g7PathEval d z hz
        let A := N.map f
        let U₀ := U.map f
        let V₀ := V.map f
        let x₀ := donorFirstCoords A col x
        let y₀ := donorSecondCoords A row col y
        ∀ (hp : (U₀.submatrix iL id).det ≠ 0) (hq : (V₀ᵀ.submatrix iR id).det ≠ 0)
          (hVU : V₀*U₀=0) (hUV : U₀ᵀ*V₀ᵀ=0)
          (hx : V₀*ᵥx₀=0) (hy : U₀ᵀ*ᵥy₀=0),
          G7CodeResidualRead d C z hz
            (g7FirstActualResidue U₀ V₀ iL hp hVU x₀ hx).val
            (g7FirstActualResidue V₀ᵀ U₀ᵀ iR hq hUV y₀ hy).val →
          G7FullDonorRead d B z hz x y := by
  classical
  let U₁ := U.map C.G
  let V₁ := V.map C.G
  obtain ⟨S,hS⟩ := g7_centre_pair_append C.D U₁ V₁ C.x C.y iL iR
  let g := S.G.comp C.G
  let N₁ := N.map g
  have hN₁ : IsUnit (N₁.submatrix row col).det := by
    change IsUnit (g.mapMatrix (N.submatrix row col)).det
    rw [← g.map_det]
    exact hN.map g
  obtain ⟨B,hB⟩ := g7_raw_pair_append S.D N₁ row col hN₁ S.x S.y ex ey
  refine ⟨⟨B.D,B.G.comp g,B.x,B.y⟩,?_⟩
  intro z hz x y
  dsimp only
  intro hp hq hVU hUV hx hy hRes
  let f := g7PathEval d z hz
  let x₀ := donorFirstCoords (N.map f) col x
  let y₀ := donorSecondCoords (N.map f) row col y
  obtain ⟨t,ht,hX,hY,hC⟩ := hRes
  let f₁ := g7PathEval C.D t ht
  have hUm : U₁.map f₁ = U.map f := by ext i j; exact hC (U i j)
  have hVm : V₁.map f₁ = V.map f := by ext i j; exact hC (V i j)
  let U₂ := U₁.map f₁
  let V₂ := V₁.map f₁
  have hp₂ : (U₂.submatrix iL id).det ≠ 0 := by change ((U₁.map f₁).submatrix iL id).det ≠ 0; rwa [hUm]
  have hq₂ : (V₂ᵀ.submatrix iR id).det ≠ 0 := by change ((V₁.map f₁)ᵀ.submatrix iR id).det ≠ 0; rwa [hVm]
  have hVU₂ : V₂ * U₂ = 0 := by change V₁.map f₁ * U₁.map f₁ = 0; rwa [hUm,hVm]
  have hUV₂ : U₂ᵀ * V₂ᵀ = 0 := by rw [← Matrix.transpose_mul,hVU₂,Matrix.transpose_zero]
  have hx₂ : V₂ *ᵥ x₀ = 0 := by change V₁.map f₁ *ᵥ x₀ = 0; rwa [hVm]
  have hy₂ : U₂ᵀ *ᵥ y₀ = 0 := by change (U₁.map f₁)ᵀ *ᵥ y₀ = 0; rwa [hUm]
  have hR₂x : f₁ ∘ C.x = (g7FirstActualResidue U₂ V₂ iL hp₂ hVU₂ x₀ hx₂).val := by
    change f₁ ∘ C.x = x₀ - U₁.map f₁ *ᵥ actualCentreLiftCoords (U₁.map f₁) iL x₀
    rw [hUm]
    exact hX
  have hR₂y : f₁ ∘ C.y = (g7FirstActualResidue V₂ᵀ U₂ᵀ iR hq₂ hUV₂ y₀ hy₂).val := by
    change f₁ ∘ C.y = y₀ - (V₁.map f₁)ᵀ *ᵥ actualCentreLiftCoords (V₁.map f₁)ᵀ iR y₀
    rw [hVm]
    exact hY
  obtain ⟨s,hs,hSx,hSy,hSg⟩ :=
    hS t ht x₀ y₀ hp₂ hq₂ hVU₂ hUV₂ hx₂ hy₂ hR₂x hR₂y
  let f₂ := g7PathEval S.D s hs
  have hG (w : Localization.Away d) : f₂ (g w) = f w :=
    (hSg (C.G w)).trans (hC w)
  have hM : N₁.map f₂ = N.map f := by ext i j; exact hG (N i j)
  obtain ⟨w,hw,hBx,hBy,hBg⟩ := hB s hs x y ⟨hM.symm ▸ hSx,hM.symm ▸ hSy⟩
  exact ⟨w,hw,hBx,hBy,fun a => (hBg (g a)).trans (hG a)⟩

#print axioms g7_full_literal_donor_from_residues
end RectangularH3.ThirdG9
