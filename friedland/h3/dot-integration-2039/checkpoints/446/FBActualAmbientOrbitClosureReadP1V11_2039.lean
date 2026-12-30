import Mathlib.Data.Complex.Basic
import FBActualAmbientOrbitClosureDefsV7_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
theorem fbActualAffineData_P1 {a b r : Nat} {M R B O : Type} [Fintype M] [Fintype R] [Fintype B] [DecidableEq M] :
    ∀ (ax : M ⊕ R ≃ Fin a) (bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r))
    (X : O → Fin a → ℂ) (Y : O → Fin b → ℂ) (C0 : Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ) (F0 G : Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ)
    (l : AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) (u : Fin a × Fin b) (j : PhysicalRecord M R B), (fbActualAffineData ax bx tag e X Y C0 F0 G l).P1 (e u) j=
      negativePrivateMotion ax bx l u j := by
  intro ax bx tag e X Y C0 F0 G l u j
  classical
  let V:Matrix (Fin a × Fin b) (PhysicalPrivate M R B) ℂ:=(ambientPrivateDerivative (physicalOwnerA ax) (physicalOwnerB bx) l).transpose
  have priv (p:PhysicalPrivate M R B):negativePrivateMotion ax bx l u (physicalPrivateRecord p)= -V u p:=private_extension_value physicalPrivateRecord V u p
  have shared (ij:PhysicalOff M):negativePrivateMotion ax bx l u (.inr (.inr ij))=0:=by
    apply shared_extension_zero physicalPrivateRecord V u
    rintro (ib|ri) h <;> cases h
  rcases j with ib|(ri|ij)
  · rcases ib with ⟨i,j⟩
    let p : PhysicalPrivate M R B := .inl (i,j)
    let row := physicalPrivateRecord p
    change _ = negativePrivateMotion ax bx l u row
    rw [priv p]
    let x0 := fbRadialX ax tag X (fbTagMark tag i)
    let x1 := fbRadialDX (R:=R) (B:=B) tag l (fbTagMark tag i)
    let y0 := fbRadialY bx tag Y (fbTagMark tag i)
    let y1 := fbRadialDY (R:=R) (B:=B) tag l (fbTagMark tag i)
    let dx0 := fbInitialRecordDX (B:=B) ax row
    let dx1 := fbMovedRecordDX l row
    let dy0 := fbInitialRecordDY (R:=R) bx row
    let dy1 := fbMovedRecordDY l row
    change x1 (e.symm (e u)).1*dy0 (e.symm (e u)).2 + x0 (e.symm (e u)).1*dy1 (e.symm (e u)).2 + dx1 (e.symm (e u)).1*y0 (e.symm (e u)).2 + dx0 (e.symm (e u)).1*y1 (e.symm (e u)).2 = -V u p
    rw [Equiv.symm_apply_apply]
    have hx1 : x1 u.1=0 := by
      change fbRadialDX (R:=R) (B:=B) tag l (tag (.inl i)) u.1 = 0
      simp [fbRadialDX]
    have hy1 : y1 u.2=0 := by
      change fbRadialDY (R:=R) (B:=B) tag l (tag (.inl i)) u.2 = 0
      simp [fbRadialDY]
    have hx0 : x0 u.1=(if u.1=ax (.inl i) then 1 else 0) := by
      change fbRadialX ax tag X (tag (.inl i)) u.1 = _
      simp [fbRadialX]
    have hy0 : y0 u.2=(if u.2=bx (.inl i) then 1 else 0) := by
      change fbRadialY bx tag Y (tag (.inl i)) u.2 = _
      simp [fbRadialY]
    have hdx1 : dx1 u.1= -ambientPrivDX l p u.1 := rfl
    have hdy1 : dy1 u.2= -ambientPrivDY l p u.2 := rfl
    rw [hx1,hy1,hx0,hy0,hdx1,hdy1,zero_mul,mul_zero,zero_add,add_zero]
    by_cases ha:u.1=ax (.inl i) <;> by_cases hb:u.2=bx (.inl i) <;> simp [V,ambientPrivateDerivative,physicalOwnerA,physicalOwnerB,physicalPrivateOwner,p,ha,hb]
    exact add_comm _ _
  · rcases ri with ⟨j,i⟩
    let p : PhysicalPrivate M R B := .inr (j,i)
    let row := physicalPrivateRecord p
    change _ = negativePrivateMotion ax bx l u row
    rw [priv p]
    let x0 := fbRadialX ax tag X (fbTagMark tag i)
    let x1 := fbRadialDX (R:=R) (B:=B) tag l (fbTagMark tag i)
    let y0 := fbRadialY bx tag Y (fbTagMark tag i)
    let y1 := fbRadialDY (R:=R) (B:=B) tag l (fbTagMark tag i)
    let dx0 := fbInitialRecordDX (B:=B) ax row
    let dx1 := fbMovedRecordDX l row
    let dy0 := fbInitialRecordDY (R:=R) bx row
    let dy1 := fbMovedRecordDY l row
    change x1 (e.symm (e u)).1*dy0 (e.symm (e u)).2 + x0 (e.symm (e u)).1*dy1 (e.symm (e u)).2 + dx1 (e.symm (e u)).1*y0 (e.symm (e u)).2 + dx0 (e.symm (e u)).1*y1 (e.symm (e u)).2 = -V u p
    rw [Equiv.symm_apply_apply]
    have hx1 : x1 u.1=0 := by
      change fbRadialDX (R:=R) (B:=B) tag l (tag (.inl i)) u.1 = 0
      simp [fbRadialDX]
    have hy1 : y1 u.2=0 := by
      change fbRadialDY (R:=R) (B:=B) tag l (tag (.inl i)) u.2 = 0
      simp [fbRadialDY]
    have hx0 : x0 u.1=(if u.1=ax (.inl i) then 1 else 0) := by
      change fbRadialX ax tag X (tag (.inl i)) u.1 = _
      simp [fbRadialX]
    have hy0 : y0 u.2=(if u.2=bx (.inl i) then 1 else 0) := by
      change fbRadialY bx tag Y (tag (.inl i)) u.2 = _
      simp [fbRadialY]
    have hdx1 : dx1 u.1= -ambientPrivDX l p u.1 := rfl
    have hdy1 : dy1 u.2= -ambientPrivDY l p u.2 := rfl
    rw [hx1,hy1,hx0,hy0,hdx1,hdy1,zero_mul,mul_zero,zero_add,add_zero]
    by_cases ha:u.1=ax (.inl i) <;> by_cases hb:u.2=bx (.inl i) <;> simp [V,ambientPrivateDerivative,physicalOwnerA,physicalOwnerB,physicalPrivateOwner,p,ha,hb]
    exact add_comm _ _
  · rw [shared]
    let x0 := fbRadialX ax tag X (fbTagMark tag ij.val.1)
    let x1 := fbRadialDX (R:=R) (B:=B) tag l (fbTagMark tag ij.val.1)
    let y0 := fbRadialY bx tag Y (fbTagMark tag ij.val.2)
    let y1 := fbRadialDY (R:=R) (B:=B) tag l (fbTagMark tag ij.val.2)
    change x1 (e.symm (e u)).1*y0 (e.symm (e u)).2+x0 (e.symm (e u)).1*y1 (e.symm (e u)).2+0+0=0
    rw [Equiv.symm_apply_apply]
    have hx1 : x1 u.1=0 := by
      change fbRadialDX (R:=R) (B:=B) tag l (tag (.inl ij.val.1)) u.1 = 0
      simp [fbRadialDX]
    have hy1 : y1 u.2=0 := by
      change fbRadialDY (R:=R) (B:=B) tag l (tag (.inl ij.val.2)) u.2 = 0
      simp [fbRadialDY]
    rw [hx1,hy1,zero_mul,mul_zero]
    simp
#check @fbActualAffineData_P1
#print axioms fbActualAffineData_P1
end RectangularH3.PaperPencil
