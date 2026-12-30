import Mathlib.Data.Complex.Basic
import FBConstructActualPhysicalChartV16_2039
import FBPhysicalProjectedSlopeV5
import FBActualBaseCompletionCoreV3
import FBActualBaseCompletionDetV4
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
noncomputable def fbRadialX {a r : Nat} {M R O : Type} :
    (M ⊕ R ≃ Fin a) → (M ⊕ O ≃ Fin r) → (O → Fin a → ℂ) → Fin r → Fin a → ℂ :=
  fun ax tag X l a0 => match tag.symm l with
  | .inl i => if a0= ax (.inl i) then 1 else 0
  | .inr o => X o a0
noncomputable def fbRadialY {b r : Nat} {M B O : Type} :
    (M ⊕ B ≃ Fin b) → (M ⊕ O ≃ Fin r) → (O → Fin b → ℂ) → Fin r → Fin b → ℂ :=
  fun bx tag Y l b0 => match tag.symm l with
  | .inl i => if b0= bx (.inl i) then 1 else 0
  | .inr o => Y o b0
noncomputable def fbRadialDX {a b r : Nat} {M R B O : Type} :
    (M ⊕ O ≃ Fin r) → (AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) → Fin r → Fin a → ℂ :=
  fun tag l j a0 => match tag.symm j with
  | .inl _ => 0
  | .inr o => ambientOrdDX l o a0
noncomputable def fbRadialDY {a b r : Nat} {M R B O : Type} :
    (M ⊕ O ≃ Fin r) → (AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) → Fin r → Fin b → ℂ :=
  fun tag l j b0 => match tag.symm j with
  | .inl _ => 0
  | .inr o => ambientOrdDY l o b0
noncomputable def fbInitialRecordDX {a : Nat} {M R B : Type} : (M ⊕ R ≃ Fin a) → PhysicalRecord M R B → Fin a → ℂ :=
  fun ax row a0 => match row with
  | .inl _ => 0
  | .inr (.inl ri) => if a0 = ax (.inr ri.1) then 1 else 0
  | .inr (.inr _) => 0
noncomputable def fbInitialRecordDY {b : Nat} {M R B : Type} : (M ⊕ B ≃ Fin b) → PhysicalRecord M R B → Fin b → ℂ :=
  fun bx row b0 => match row with
  | .inl ib => if b0 = bx (.inr ib.2) then 1 else 0
  | .inr _ => 0
noncomputable def fbMovedRecordDX {a b : Nat} {M R B O : Type} :
    (AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) → PhysicalRecord M R B → Fin a → ℂ :=
  fun l row a0 => match row with
  | .inl ib => -ambientPrivDX l (.inl ib) a0
  | .inr (.inl ri) => -ambientPrivDX l (.inr ri) a0
  | .inr (.inr _) => 0
noncomputable def fbMovedRecordDY {a b : Nat} {M R B O : Type} :
    (AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) → PhysicalRecord M R B → Fin b → ℂ :=
  fun l row b0 => match row with
  | .inl ib => -ambientPrivDY l (.inl ib) b0
  | .inr (.inl ri) => -ambientPrivDY l (.inr ri) b0
  | .inr (.inr _) => 0
noncomputable def fbTagMark {r : Nat} {M O : Type} : (M ⊕ O ≃ Fin r) → (M ↪ Fin r) :=
  fun tag => ⟨fun i => tag (.inl i), by intro i j h; exact Sum.inl.inj (tag.injective h)⟩
noncomputable def fbActualAffineData {a b r : Nat} {M R B O : Type} :
    ∀ (_ax : M ⊕ R ≃ Fin a) (_bx : M ⊕ B ≃ Fin b) (tag : M ⊕ O ≃ Fin r) (e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)),
    (O → Fin a → ℂ) → (O → Fin b → ℂ) → Matrix (Fin a × Fin b) (Fin (a*b-r)) ℂ → Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ → Matrix (Fin (a*b-r)) (Fin a × Fin b) ℂ →
    (AmbientDirection O (Fin a) (Fin b) (PhysicalPrivate M R B) → ℂ) → FBActualCurveData (R:=R) (B:=B) e (fbTagMark tag) :=
  fun ax bx tag e X Y C0 F0 G l =>
    ⟨fbRadialX ax tag X,fbRadialDX (R:=R) (B:=B) tag l,fbRadialY bx tag Y,fbRadialDY (R:=R) (B:=B) tag l,
     fbInitialRecordDX (B:=B) ax,fbMovedRecordDX l,fbInitialRecordDY (R:=R) bx,fbMovedRecordDY l,
     C0.submatrix e.symm _root_.id,F0.submatrix _root_.id e.symm,G.submatrix _root_.id e.symm⟩

#check @fbRadialX
#print axioms fbRadialX
#check @fbRadialY
#print axioms fbRadialY
#check @fbRadialDX
#print axioms fbRadialDX
#check @fbRadialDY
#print axioms fbRadialDY
#check @fbInitialRecordDX
#print axioms fbInitialRecordDX
#check @fbInitialRecordDY
#print axioms fbInitialRecordDY
#check @fbMovedRecordDX
#print axioms fbMovedRecordDX
#check @fbMovedRecordDY
#print axioms fbMovedRecordDY
#check @fbTagMark
#print axioms fbTagMark
#check @fbActualAffineData
#print axioms fbActualAffineData
end RectangularH3.PaperPencil
