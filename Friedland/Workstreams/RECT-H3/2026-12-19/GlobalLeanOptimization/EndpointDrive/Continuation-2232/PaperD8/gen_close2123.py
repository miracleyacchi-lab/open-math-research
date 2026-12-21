from pathlib import Path
o=Path(__file__).resolve().parent
s=''.join(f'import D8LinkedCoreInv{i}To{i+8}2123\n' for i in range(0,48,8))
s+=''.join(f'import D8LinkedAlt{i}2123\n' for i in range(8))
s+='''
namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Matrix
open scoped BigOperators

theorem linked_core_injective2123 : Function.Injective linkedCore1920.mulVec := by
  have hM : coreInv2123 * coreFlat2123 = 1 := by
    ext i k
'''
for lo in range(0,48,8):
 hi=lo+8
 if hi!=48: s+=f'    by_cases hh{hi} : i.val < {hi}\n    · '
 else:s+='    '
 s+=f'let r : Fin 8 := ⟨i.val-{lo}, by have := i.isLt; omega⟩\n'
 ind='      ' if hi!=48 else '    '
 s+=ind+f'have he : (⟨{lo}+r.val, by have := r.isLt; omega⟩ : Fin 48) = i := Fin.ext (by dsimp [r]; omega)\n'
 s+=ind+f'simpa only [he,Matrix.one_apply] using linkedCoreInv{lo}To{hi}2123 r k\n'
s+='''  have hf : Function.Injective coreFlat2123.mulVec := by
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
  exact congrFun h' (coreF2123 j)

theorem linked_alt_injective_all2123 (i : Fin 8) :
    Function.Injective (linkedQ2018 * linkedAlt1920 i).mulVec := by
  fin_cases i
'''
for i in range(8):s+=f'  · exact linked_alt{i}_injective2123\n'
s+='''theorem linked_alt_annihilation_all2123 (i k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 i)) i k = 0 := by
  fin_cases i
'''
for i in range(8):s+=f'  · exact linked_alt{i}_annihilate2123 k\n'
s+='''
theorem linked_actual_15_2123 :
    GaleDirect (rawMark ∘ linkedPos1920) (fun t j => (linkedL1920 t j : ℂ))
      (fun p i => (actualX p i : ℂ)) (fun p j => (actualY p j : ℂ)) :=
  linked_actual_gale_of_quotient1920 linkedQ2018 linkedL2123
    linked_core_injective2123 linked_Q_core_zero2018 linked_alt_injective_all2123
    linked_alt_annihilation_all2123 linked_shared_injective2123

#print axioms linked_core_injective2123
#print axioms linked_actual_15_2123
end RectangularH3.D8Arm1552
'''
s='import D8LinkedCoreRest2018\n'+s
(o/'D8LinkedActualWitness2123.lean').write_text(s)
