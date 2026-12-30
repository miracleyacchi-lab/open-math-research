import Mathlib.Data.Complex.Basic
import FBActualAmbientOrbitClosureDefsV7_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
theorem fbActualAffineData_M1_ord {a b r:Nat} {M R B O:Type} :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (o : O), (fbActualAffineData ax bx tag e X Y C0 F0 G l).M1 (e u) (.inl (tag (.inr o)))=
      (ambientOrdDerivative X Y l) o u := by
  intro ax bx tag e X Y C0 F0 G l u o
  simp [fbActualAffineData,FBActualCurveData.M1,fbFrameCoeff,fbRadialX,fbRadialY,
    fbRadialDX,fbRadialDY,ambientOrdDerivative,add_comm]

theorem fbActualAffineData_M1_fixed {a b r:Nat} {M R B O:Type} :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (i : M), (fbActualAffineData ax bx tag e X Y C0 F0 G l).M1 (e u) (.inl (tag (.inl i)))=0 := by
  intro ax bx tag e X Y C0 F0 G l u i
  simp [fbActualAffineData,FBActualCurveData.M1,fbFrameCoeff,fbRadialDX,fbRadialDY]

theorem fbActualAffineData_M0_rad {a b r:Nat} {M R B O:Type} :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (j : Fin r), (fbActualAffineData ax bx tag e X Y C0 F0 G l).M0 (e u) (.inl j)=
      (ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)) j u := by
  intro ax bx tag e X Y C0 F0 G l u j
  simp [fbActualAffineData,FBActualCurveData.M0,fbDiagM0,fbFrameCoeff,ambientRadial]

theorem fbActualAffineData_M0_comp {a b r:Nat} {M R B O:Type} :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (j : Fin (a*b-r)), (fbActualAffineData ax bx tag e X Y C0 F0 G l).M0 (e u) (.inr j)=C0 u j := by
  intro ax bx tag e X Y C0 F0 G l u j
  simp [fbActualAffineData,FBActualCurveData.M0,fbDiagM0,fbFrameCoeff]
#check @fbActualAffineData_M1_ord
#print axioms fbActualAffineData_M1_ord
#check @fbActualAffineData_M1_fixed
#print axioms fbActualAffineData_M1_fixed
#check @fbActualAffineData_M0_rad
#print axioms fbActualAffineData_M0_rad
#check @fbActualAffineData_M0_comp
#print axioms fbActualAffineData_M0_comp
end RectangularH3.PaperPencil
