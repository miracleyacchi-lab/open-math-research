import CyclicActualConsumer2342
import CyclicTailZero2342
import G29OneTargetNativeGroup

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix

def nativeCenter2342 (_ : Fin 25) (g : Fin 25) : ℂ := g.val
def nativeSpeed2342 (i : Fin 25) (j : Fin (M i.val)) : ℂ := j.val

noncomputable def nativeDirection2342 (_ : Fin 25) (g h : Fin 25) : ℂ :=
  if g = h then 1 else 0

theorem native_center_inj2342 (i : Fin 25) : Function.Injective (nativeCenter2342 i) := by
  intro g h he
  apply Fin.ext
  exact Nat.cast_injective he

theorem native_speed_inj2342 (i : Fin 25) : Function.Injective (nativeSpeed2342 i) := by
  intro g h he
  apply Fin.ext
  exact Nat.cast_injective he

noncomputable def nativeM2342 :=
  cyclicCommonMatrix2342 nativeGroup2342 nativeCenter2342 nativeSpeed2342 nativeDirection2342

theorem g29_grid_of_exact_projected2342 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (hTail : Function.Surjective ((g29NativeQuotient2320 t).comp
      (nativeM2342.map (eval (physicalSeed2342 t))).mulVecLin)) :
    GridSpan 25 47 75 608 :=
  cyclic_actual_grid_of_projected2342 nativeGroup2342 nativeCenter2342 nativeSpeed2342
    nativeDirection2342 native_center_inj2342 native_speed_inj2342 t ht hTail

#print axioms g29_grid_of_exact_projected2342
end RectangularH3.G29OneTarget
