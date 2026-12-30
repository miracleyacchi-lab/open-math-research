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
    let row : PhysicalRecord M R B := .inl (i,j)
    change fbRadialX ax tag X (fbTagMark tag i) (e.symm (e u)).1 * fbInitialRecordDY (R:=R) bx row (e.symm (e u)).2 + fbInitialRecordDX (B:=B) ax row (e.symm (e u)).1 * fbRadialY bx tag Y (fbTagMark tag i) (e.symm (e u)).2 = if u=physicalRecordCell ax bx row then 1 else 0
    rw [Equiv.symm_apply_apply]
    have hx : fbRadialX ax tag X (fbTagMark tag i) u.1=(if u.1=ax (.inl i) then 1 else 0)  := by
      change fbRadialX ax tag X (tag (.inl i)) u.1 = _
      simp [fbRadialX]
    have hdy : fbInitialRecordDY (R:=R) bx row u.2=(if u.2=bx (.inr j) then 1 else 0) := rfl
    have hdx : fbInitialRecordDX (B:=B) ax row u.1=0 := rfl
    rw [hx,hdy,hdx,zero_mul,add_zero]
    by_cases ha:u.1=ax (.inl i) <;> by_cases hb:u.2=bx (.inr j) <;> simp [row,physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
  · rcases ri with ⟨j,i⟩
    let row : PhysicalRecord M R B := .inr (.inl (j,i))
    change fbRadialX ax tag X (fbTagMark tag i) (e.symm (e u)).1 * fbInitialRecordDY (R:=R) bx row (e.symm (e u)).2 + fbInitialRecordDX (B:=B) ax row (e.symm (e u)).1 * fbRadialY bx tag Y (fbTagMark tag i) (e.symm (e u)).2 = if u=physicalRecordCell ax bx row then 1 else 0
    rw [Equiv.symm_apply_apply]
    have hdy : fbInitialRecordDY (R:=R) bx row u.2=0 := rfl
    have hdx : fbInitialRecordDX (B:=B) ax row u.1=(if u.1=ax (.inr j) then 1 else 0) := rfl
    have hy : fbRadialY bx tag Y (fbTagMark tag i) u.2=(if u.2=bx (.inl i) then 1 else 0)  := by
      change fbRadialY bx tag Y (tag (.inl i)) u.2 = _
      simp [fbRadialY]
    rw [hdy,mul_zero,hdx,hy,zero_add]
    by_cases ha:u.1=ax (.inr j) <;> by_cases hb:u.2=bx (.inl i) <;> simp [row,physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
  · change fbRadialX ax tag X (fbTagMark tag ij.val.1) (e.symm (e u)).1 * fbRadialY bx tag Y (fbTagMark tag ij.val.2) (e.symm (e u)).2 + 0 = if u=physicalRecordCell ax bx (.inr (.inr ij)) then 1 else 0
    rw [Equiv.symm_apply_apply,add_zero]
    have hx : fbRadialX ax tag X (fbTagMark tag ij.val.1) u.1=(if u.1=ax (.inl ij.val.1) then 1 else 0)  := by
      change fbRadialX ax tag X (tag (.inl ij.val.1)) u.1 = _
      simp [fbRadialX]
    have hy : fbRadialY bx tag Y (fbTagMark tag ij.val.2) u.2=(if u.2=bx (.inl ij.val.2) then 1 else 0)  := by
      change fbRadialY bx tag Y (tag (.inl ij.val.2)) u.2 = _
      simp [fbRadialY]
    rw [hx,hy]
    by_cases ha:u.1=ax (.inl ij.val.1) <;> by_cases hb:u.2=bx (.inl ij.val.2) <;> simp [physicalRecordCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]

#check @fbActualAffineData_P0
#print axioms fbActualAffineData_P0
end RectangularH3.PaperPencil
