import CyclicNativeRawGuard2320

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators

def yBank2320 (t : RawYZ2320 → ℂ) (g : Fin 25) (j : Fin (M g.val)) (l : Fin 47) : ℂ :=
  t (rawYIndex2320 (nativeLabel g j) l)

def zBank2320 (t : RawYZ2320 → ℂ) (g : Fin 25) (j : Fin (M g.val)) (k : Fin 75) : ℂ :=
  t (rawZIndex2320 (nativeLabel g j) k)

def yRemoved2320 (t : RawYZ2320 → ℂ) (g : Fin 25) :=
  Submodule.span ℂ (Set.range (yBank2320 t g))

def zRemoved2320 (t : RawYZ2320 → ℂ) (g : Fin 25) :=
  Submodule.span ℂ (Set.range (Sum.elim (zBank2320 t g) (zBank2320 t (ownerPrev2320 g))))

theorem next_prev2320 (g : Fin 25) : ownerNext2320 (ownerPrev2320 g) = g := by
  apply Fin.ext
  change ((g.val + 24) % 25 + 1) % 25 = g.val
  have hg := g.isLt
  omega


#print axioms next_prev2320
end RectangularH3.G29OneTarget
