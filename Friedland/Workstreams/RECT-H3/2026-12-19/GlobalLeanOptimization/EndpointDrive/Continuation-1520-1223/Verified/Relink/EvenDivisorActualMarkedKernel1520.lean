import EvenDivisorNormalPrefix1442
import FourEpsilonReadback1405
namespace RectangularH3.EvenDivisor
open Matrix Module RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Literal matrix coordinates of the actual residual form. No
independently chosen coefficient array: both directions are a linear
equivalence on the original Fin k × Fin l coordinates. -/
def formCoordinateEquiv1520 (l k:ℕ):
    Form1442 l k ≃ₗ[ℂ] (Fin k×Fin l→ℂ) := by
  let E : Matrix (Fin k) (Fin l) ℂ ≃ₗ[ℂ] (Fin k×Fin l→ℂ) :=
    { toFun:=fun M p=>M p.1 p.2
      invFun:=fun v i j=>v (i,j)
      left_inv:=by intro M;rfl
      right_inv:=by intro v;funext ⟨i,j⟩;rfl
      map_add':=by intros;rfl
      map_smul':=by intros;rfl }
  exact LinearMap.toMatrix'.trans E

theorem formCoordinate_read1520 {l k:ℕ} (F:Form1442 l k) (rx:Fin k×Fin l) :
    formCoordinateEquiv1520 l k F rx=F.toMatrix' rx.1 rx.2:=rfl

/-- Exact ordinary row of the original raw marked matrix on the same
form F. This is the hFirst input of ordinary_tail_fixed_prefix1442,
not a second rank test independent of the marked one. -/
theorem paper_raw_ordinary_read1520 {R:Type*} [Fintype R] {D m k l:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix R (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×R) ℂ)
    (F:Form1442 l k) (h:Fin 2) (i:Fin m) :
    (paperRawQuotientTests1405 t ζ Y w u P *ᵥformCoordinateEquiv1520 l k F) (.inl h,i)=
      dotProduct (F (ζ i)) (fun r=>∑ v:R,P r (h,v)*Y v i) := by
  classical
  rw [←LinearMap.toMatrix'_mulVec F (ζ i)]
  change (∑ rx:Fin k×Fin l, (∑ z:R,P rx.1 (h,z)*Y z i)*ζ i rx.2*F.toMatrix' rx.1 rx.2)=_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Actual residual solution space of selected marked rows. -/
def markedResidual1520 {J:Type*} [Fintype J] {k l:ℕ}
    (M:Matrix J (Fin k×Fin l) ℂ):Submodule ℂ (Form1442 l k) :=
  LinearMap.ker (M.mulVecLin.comp (formCoordinateEquiv1520 l k).toLinearMap)

theorem markedResidual_mem1520 {J:Type*} [Fintype J] {k l:ℕ}
    (M:Matrix J (Fin k×Fin l) ℂ) (F:Form1442 l k) :
    F∈markedResidual1520 M ↔ M*ᵥformCoordinateEquiv1520 l k F=0:=Iff.rfl

/-- When selected actual rows are independent, the remaining D-space
has exactly the paper's dimension defect. -/
theorem markedResidual_dim1520 {J:Type*} [Fintype J] {k l:ℕ}
    (M:Matrix J (Fin k×Fin l) ℂ) (hS:Function.Surjective M.mulVec) :
    Module.finrank ℂ (markedResidual1520 M)+Fintype.card J=k*l := by
  let E:=formCoordinateEquiv1520 l k
  let A:=M.mulVecLin.comp E.toLinearMap
  have hAS:Function.Surjective A:=hS.comp E.surjective
  have hr:=A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hAS,finrank_top,Module.finrank_pi] at hr
  have he:=E.finrank_eq
  simp [Fintype.card_prod] at he
  change Module.finrank ℂ (LinearMap.ker A)+Fintype.card J=k*l
  omega

theorem markedResidual_ordinary1520 {R J:Type*} [Fintype R] [Fintype J] {D m k l:ℕ}
    (sel:J↪PaperTestRows1405 D m)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix R (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×R) ℂ)
    (hOrd:∀ h:Fin 2,∀ i:Fin m,∃ j:J,sel j=(.inl h,i)) :
    ∀ (F:markedResidual1520 ((paperRawQuotientTests1405 t ζ Y w u P).submatrix sel id)) h i,
      dotProduct (F.val (ζ i)) (fun r=>∑ v:R,P r (h,v)*Y v i)=0 := by
  intro F h i
  obtain ⟨j,hj⟩:=hOrd h i
  have h0:=(markedResidual_mem1520 _ F.val).mp F.property
  have h1:=congrFun h0 j
  change (paperRawQuotientTests1405 t ζ Y w u P*ᵥformCoordinateEquiv1520 l k F.val) (sel j)=0 at h1
  rw [hj,paper_raw_ordinary_read1520] at h1
  exact h1

#print axioms markedResidual_dim1520
#print axioms markedResidual_ordinary1520
end
end RectangularH3.EvenDivisor
