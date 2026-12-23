import PaperNativeNormalLower1550
import PaperNativeNormalRows1550
import PaperNativeBaseGraph1550

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {E I O H Z D : Type}
variable [Fintype E] [Fintype I] [Fintype O] [Fintype H] [DecidableEq H]
  [Fintype Z] [Fintype D]

theorem paper_native_lambda_base1550
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ))
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (g : ℕ) (hG : ∀i,finrank ℂ ((K i)⊓P : Submodule ℂ (E→ℂ))=g)
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hp : finrank ℂ P=Fintype.card H)
    (hD : Fintype.card D≤
      (finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+Fintype.card O*finrank ℂ P)-
        Fintype.card I*g)
    : ∃ (C : H→I→ℂ) (row : H→E) (A0 : Matrix E H ℂ) (alpha : D→E×H),
      Matrix.of (fun z h=>paperSupport1405 K F (C h) z)=A0 ∧
      Matrix.of (fun h j=>paperSupport1405 K F (C j) (row h))=(1 : Matrix H H ℂ) ∧
      ∀v : D→ℂ,∃ x : paperGammaX1405 K Γ P,
        ∀d,paperNormalRead1520 K Γ F P C row x (alpha d)=v d := by
  classical
  obtain ⟨C,row,A₀,hA0,hPivot,hA⟩ := paper_native_base_graph1550 (H:=H) K F P hspan hE hp
  let X := paperGammaX1405 K Γ P
  let N : X→ₗ[ℂ] (E×H→ℂ) := paperNormalRead1520 K Γ F P C row
  have hd : finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+Fintype.card O*finrank ℂ P ≤
      finrank ℂ (LinearMap.range N)+Fintype.card I*g :=
    paper_native_normal_lower1550 (E:=E) (I:=I) (O:=O) (H:=H) K Γ F P hspan hF hMax hSupportMax g hG C row hA
  have hn : (finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+Fintype.card O*finrank ℂ P)-Fintype.card I*g ≤
      finrank ℂ (LinearMap.range N) :=
    Nat.sub_le_iff_le_add.mpr hd
  have hrD : Fintype.card D≤finrank ℂ (LinearMap.range N) := Nat.le_trans hD hn
  have hs : ∃ alpha : D→E×H, ∀v : D→ℂ,∃ x : X, ∀d,N x (alpha d)=v d :=
    paper_native_normal_rows1550 (D:=D) K Γ F P C row hrD
  rcases hs with ⟨alpha,hsurj⟩
  refine ⟨C,row,A₀,alpha,hA0,hPivot,?_⟩
  change ∀v : D→ℂ,∃ x : X,∀d,N x (alpha d)=v d
  exact hsurj

#print axioms paper_native_lambda_base1550
end
end RectangularH3.PaperPencil
