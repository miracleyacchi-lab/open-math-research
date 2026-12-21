import CyclicCommonNative2342
import CyclicSeedSpans2342
import CyclicGridFromNativeHead2320

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

/-- Exact entry point for the actual same-seed rank only. Neither the legal
physical range nor the quotient kernel is an additional assumption. -/
theorem cyclic_actual_grid_of_projected2342 (hc : ∀ i, Function.Injective (center i))
    (hs : ∀ i, Function.Injective (speed i)) (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (hTail : Function.Surjective ((g29NativeQuotient2320 t).comp
      ((cyclicCommonMatrix2342 A center speed V).map (eval (physicalSeed2342 t))).mulVecLin)) :
    GridSpan 25 47 75 608 := by
  apply grid_G29_of_native_head_and_tail2320
    (cyclicCommonMatrix2342 A center speed V) (cyclicLegalGuard2342 A center speed)
    (cyclic_legal_guard_ne2342 A center speed hc) Sum.inl (physicalSeed2342 t)
    (cyclicX2342 A center speed V) (fun t p l => t (yi2342 p l)) (fun t p l => t (zi2342 p l))
  · exact ht
  · exact cyclic_seed_y2342 A center speed V t
  · exact cyclic_seed_own2342 A center speed V t
  · intro g j u
    have hh := cyclic_seed_prev_next2342 A center speed V t hc (ownerPrev2320 g) j u
    rw [next_prev2320] at hh
    exact hh
  · exact hTail
  · intro t he j
    exact cyclic_common_native2342 A center speed V t hs he j

#print axioms cyclic_actual_grid_of_projected2342
end RectangularH3.G29OneTarget
