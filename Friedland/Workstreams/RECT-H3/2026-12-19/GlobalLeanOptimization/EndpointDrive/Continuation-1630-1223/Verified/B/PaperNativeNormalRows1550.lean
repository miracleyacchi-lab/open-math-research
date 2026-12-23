import PaperSupportNormalRead1520

namespace RectangularH3.PaperPencil
open Module LinearMap Matrix
noncomputable section
variable {E I O H D : Type} [Fintype E] [Fintype I] [Fintype H] [Fintype D]

theorem paper_native_normal_rows1550
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ)) (C : H→I→ℂ) (row : H→E)
    (hD : Fintype.card D≤finrank ℂ (LinearMap.range (paperNormalRead1520 K Γ F P C row))) :
    ∃ alpha : D→E×H, ∀ v : D→ℂ,∃ x : paperGammaX1405 K Γ P,
      ∀d,paperNormalRead1520 K Γ F P C row x (alpha d)=v d := by
  classical
  let N := paperNormalRead1520 K Γ F P C row
  let M := LinearMap.range N
  let J : M→ₗ[ℂ] (E×H→ℂ) := M.subtype
  have hJ : LinearMap.range J=M := Submodule.range_subtype M
  have hR : Fintype.card D≤finrank ℂ (LinearMap.range J) := by
    rw [hJ]
    exact hD
  obtain ⟨alpha,hs⟩ := paper_normal_rows_surjective1520 (D:=D) J hR
  refine ⟨alpha,?_⟩
  intro v
  obtain ⟨y,hy⟩ := hs v
  obtain ⟨x,hx⟩ : ∃ x,N x=y.val := y.property
  exact ⟨x,fun d=>(congrFun hx (alpha d)).trans (hy d)⟩

#print axioms paper_native_normal_rows1550
end
end RectangularH3.PaperPencil
