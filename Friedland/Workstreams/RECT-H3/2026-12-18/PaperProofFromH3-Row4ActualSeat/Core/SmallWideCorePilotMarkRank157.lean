import SmallWideCorePilotData157

namespace RectangularH3.FortyEight.SmallWide.Pilot157
open Matrix
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def freeF157 : Fin 7 → Fin 9 × Fin 2 := ![(⟨5, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨0, by decide⟩), (⟨6, by decide⟩, ⟨1, by decide⟩), (⟨7, by decide⟩, ⟨0, by decide⟩), (⟨7, by decide⟩, ⟨1, by decide⟩), (⟨8, by decide⟩, ⟨0, by decide⟩), (⟨8, by decide⟩, ⟨1, by decide⟩)]

def markPivot157 : Fin 6 → Fin 2 → Fin 7 := ![![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1]]

def markInv157 : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 1009) := ![![![729, 499], ![244, 572]], ![![554, 223], ![218, 693]], ![![740, 695], ![490, 986]], ![![909, 79], ![263, 710]], ![![872, 65], ![560, 822]], ![![0, 711], ![1, 345]]]


theorem fmod_injective157 : Function.Injective fmod.mulVec := by
  apply injective_of_modular_minor_inverse157 fmod freeF157 (B := 1)
  rw [Matrix.one_mul]
  ext i j
  revert j
  fin_cases i <;> decide

theorem fmod_mark_injective157 (i : Fin 6) :
    Function.Injective (Matrix.of fun d j => fmod (i.castLE (by decide : 6 ≤ 9),j) d).mulVec := by
  let A : Matrix (Fin 7) (Fin 2) (ZMod 1009) :=
    Matrix.of fun d j => fmod (i.castLE (by decide : 6 ≤ 9),j) d
  change Function.Injective A.mulVec
  apply injective_of_modular_minor_inverse157 A (markPivot157 i) (markInv157 i)
  ext a b
  revert b
  fin_cases i <;> fin_cases a <;> decide

theorem lifted_unequal_rank157 (F₀ : Matrix (Fin 9 × Fin 2) (Fin 7) ℤ)
    (h : F₀.map (Int.castRingHom (ZMod 1009)) = fmod) :
    Function.Injective (F₀.map (Int.castRingHom ℂ)).mulVec ∧
    ∀ i : Fin 6, Function.Injective
      (Matrix.of fun d j => (F₀ (i.castLE (by decide : 6 ≤ 9),j) d : ℂ)).mulVec := by
  constructor
  · apply int_injective_of_mod_injective157 (r := 1009)
    rw [h]
    exact fmod_injective157
  · intro i
    let A : Matrix (Fin 7) (Fin 2) ℤ :=
      Matrix.of fun d j => F₀ (i.castLE (by decide : 6 ≤ 9),j) d
    change Function.Injective (A.map (Int.castRingHom ℂ)).mulVec
    apply int_injective_of_mod_injective157 (r := 1009)
    have hm : A.map (Int.castRingHom (ZMod 1009)) =
        Matrix.of fun d j => fmod (i.castLE (by decide : 6 ≤ 9),j) d := by
      ext d j
      exact congrFun (congrFun h (i.castLE (by decide : 6 ≤ 9),j)) d
    rw [hm]
    exact fmod_mark_injective157 i

#print axioms lifted_unequal_rank157
end
end RectangularH3.FortyEight.SmallWide.Pilot157
