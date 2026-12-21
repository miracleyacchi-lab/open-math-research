import D8GaleFactored1422
import D8GaleRepresentatives1353

namespace RectangularH3.Case3aD8Gale
open Gale Matrix
noncomputable section
set_option maxRecDepth 30000

/-- Both representative rosters retain exactly the frozen original labels. -/
def smallSlots1422 (i : I2) : I8 :=
  finSumFinEquiv.symm (Fin.castLE (by decide : 2+12 ≤ 8+49) (finSumFinEquiv i))

theorem nestedRoster1422 : ∀ i, e8 (smallSlots1422 i) = e2 i := by
  decide +kernel

abbrev M57_1422 := Matrix (Fin 38 × Fin 13) (Fin 57) GaleF1422
abbrev H57_1422 := I8 → Matrix (Fin 57) (Fin 8) GaleF1422

/-- Only 57 physical marked kernel containments are supplied. The 14-mark
certificate uses the same original pair kernel and the same marked kernels. -/
theorem grid_13_38_375_of_shared_57_1422
    (N : M57_1422) (H : H57_1422) (pick : Fin 57 → Fin 38 × Fin 13)
    (hFree : ∀ a b, N (pick a) b = if a = b then 1 else 0)
    (hPair : ∀ V, pairZero1422 x y V → ∃ z, ∀ j i, V j i = N.mulVec z (j,i))
    (hArm : ∀ t z, armsZero1422 x y (e8 t) (fun j i => N.mulVec z (j,i)) →
      ∃ w, z = (H t).mulVec w)
    (hLarge : Function.Injective (galeReduced1422 L8 H).mulVec)
    (hSmall : Function.Injective (galeReduced1422 L2 (H ∘ smallSlots1422)).mulVec) :
    GridSpan 13 38 375 437 := by
  apply grid_13_38_375_of_two_mod_tests1353
  · exact actual_gale_inj_of_factored1422 e8 L8 x y N H pick hFree hPair hArm hLarge
  · apply actual_gale_inj_of_factored1422 e2 L2 x y N (H ∘ smallSlots1422) pick hFree hPair
    · intro t z hz
      apply hArm (smallSlots1422 t) z
      rwa [nestedRoster1422]
    · exact hSmall

#print axioms nestedRoster1422
#print axioms grid_13_38_375_of_shared_57_1422
end
end RectangularH3.Case3aD8Gale
