import D8LinkedCoreInv0To82123
import D8LinkedCoreInv8To162123
import D8LinkedCoreInv16To242123
import D8LinkedCoreInv24To322123
import D8LinkedCoreInv32To402123
import D8LinkedCoreInv40To482123
namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Matrix
open scoped BigOperators

theorem linked_core_injective2123 : Function.Injective linkedCore1920.mulVec := by
  have hM : coreInv2123 * coreFlat2123 = 1 := by
    ext i k
    by_cases hh8 : i.val < 8
    · let r : Fin 8 := ⟨i.val-0, by have := i.isLt; omega⟩
      have he : (⟨0+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
      simpa only [he,Matrix.one_apply] using linkedCoreInv0To82123 r k
    by_cases hh16 : i.val < 16
    · let r : Fin 8 := ⟨i.val-8, by have := i.isLt; omega⟩
      have he : (⟨8+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
      simpa only [he,Matrix.one_apply] using linkedCoreInv8To162123 r k
    by_cases hh24 : i.val < 24
    · let r : Fin 8 := ⟨i.val-16, by have := i.isLt; omega⟩
      have he : (⟨16+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
      simpa only [he,Matrix.one_apply] using linkedCoreInv16To242123 r k
    by_cases hh32 : i.val < 32
    · let r : Fin 8 := ⟨i.val-24, by have := i.isLt; omega⟩
      have he : (⟨24+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
      simpa only [he,Matrix.one_apply] using linkedCoreInv24To322123 r k
    by_cases hh40 : i.val < 40
    · let r : Fin 8 := ⟨i.val-32, by have := i.isLt; omega⟩
      have he : (⟨32+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
      simpa only [he,Matrix.one_apply] using linkedCoreInv32To402123 r k
    let r : Fin 8 := ⟨i.val-40, by have := i.isLt; omega⟩
    have he : (⟨40+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)
    simpa only [he,Matrix.one_apply] using linkedCoreInv40To482123 r k
  have hf : Function.Injective coreFlat2123.mulVec := by
    intro x y h
    have hx := congrArg coreInv2123.mulVec h
    simpa only [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec] using hx
  intro x y h
  have hw (u : Fin 6 × Fin 8 → LField1920) :
      coreFlat2123.mulVec (u ∘ coreF2123.symm) = linkedCore1920.mulVec u := by
    funext i
    simp only [Matrix.mulVec,dotProduct,coreFlat2123,Function.comp_apply]
    rw [← coreF2123.sum_comp]
    simp only [Equiv.symm_apply_apply]
  have h' := hf ((hw x).trans (h.trans (hw y).symm))
  funext j
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h' (coreF2123 j)

#print axioms linked_core_injective2123
end RectangularH3.D8Arm1552
