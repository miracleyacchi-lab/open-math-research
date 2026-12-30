import Mathlib.Data.Complex.Basic
import FBActualAmbientOrbitClosureDefsV7_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
theorem fbActualAffineData_P0 {a b r : Nat} {M R B O : Type} [DecidableEq M] :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (j : PhysicalRecord M R B), (fbActualAffineData ax bx tag e X Y C0 F0 G l).P0 (e u) j=
      if u=physicalRecordCell ax bx j then 1 else 0 := by
  intro ax bx tag e X Y C0 F0 G l u j
  classical
  rcases j with ib|(ri|ij)
  · rcases ib with ⟨i,j⟩
    by_cases ha:u.1=ax (.inl i) <;> by_cases hb:u.2=bx (.inr j) <;>
      simp [fbActualAffineData,FBActualCurveData.P0,fbRecordLeft,fbRecordRight,fbTagMark,fbRadialX,fbRadialY,
        fbInitialRecordDX,fbInitialRecordDY,physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
  · rcases ri with ⟨j,i⟩
    by_cases ha:u.1=ax (.inr j) <;> by_cases hb:u.2=bx (.inl i) <;>
      simp [fbActualAffineData,FBActualCurveData.P0,fbRecordLeft,fbRecordRight,fbTagMark,fbRadialX,fbRadialY,
        fbInitialRecordDX,fbInitialRecordDY,physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
  · by_cases ha:u.1=ax (.inl ij.val.1) <;> by_cases hb:u.2=bx (.inl ij.val.2) <;>
      simp [fbActualAffineData,FBActualCurveData.P0,fbRecordLeft,fbRecordRight,fbTagMark,fbRadialX,fbRadialY,
        physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
#check @fbActualAffineData_P0
#print axioms fbActualAffineData_P0
end RectangularH3.PaperPencil
