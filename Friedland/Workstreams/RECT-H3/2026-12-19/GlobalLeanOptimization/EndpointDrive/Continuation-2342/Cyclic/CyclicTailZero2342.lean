import CyclicCommonMatrix2342

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)

/-- The concrete seed uses the same original quotient data as the head. The
group obtains exactly the Fourier-free weighted row, with the cofactor of
the first own-pivot chart and the predecessor compensation killed by ε=0. -/
theorem cyclic_tail_zero2342 (dest : Fin 25 → G → Fin 25) (t : RawYZ2320 → ℂ)
    (i : Fin 25) (u : Fin (M i.val)) (w : JIdx2320 i) (q : TensorIndex 25 47 75) :
    eval (physicalSeed2342 t) (cyclicTailMatrix2342 A center speed
      (fun i G h => if dest i G = h then 1 else 0) i u w q) =
      (if dest i (A i u) = q.1 then
          eval (physicalSeed2342 t) (etaProduct2258 (A i) (center i) (speed i) eta2342 u) *
          (∑ j, if j ≠ u ∧ A i j = A i u then
            eval (physicalSeed2342 t) (nativeWeight2320
              (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1) j) *
                t (rawYIndex2320 (nativeLabel i j) q.2.1) else 0)
        else 0) * t (rawZIndex2320 (nativeLabel i u) q.2.2) := by
  exact compensated_tail_seed_receiver2320 (nativeLabel i) (nativeLabel (ownerNext2320 i))
    (A i) (center i) (speed i) (dest i) eta2342 eps2342 (physicalSeed2342 t) rfl rfl yi2342 zi2342
    (cyclicTilt2342 A center speed (fun i G h => if dest i G = h then 1 else 0) (ownerNext2320 i))
    u _ _ q

#print axioms cyclic_tail_zero2342
end RectangularH3.G29OneTarget
