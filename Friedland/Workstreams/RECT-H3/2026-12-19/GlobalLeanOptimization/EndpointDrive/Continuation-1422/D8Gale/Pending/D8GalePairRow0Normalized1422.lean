import D8GalePairRow01422
import D8GalePairBasis1422

namespace RectangularH3.Case3aD8Gale
open Matrix
open scoped BigOperators

theorem pair_row0_normalized1422 :
    ∀ p : Fin 437 ⊕ Fin 57,
      (∑ t, (pairInvRow01422 t : ZMod 1009) * (PN t (finSumFinEquiv p) : ZMod 1009)) =
      p.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) 0 q)
        (fun f => -Ntop1422 0 f) := by
  intro p
  rw [pair_row_0_physical1422]
  cases p
  · exact (show ∀ q : Fin 437, (pairResRow01422 (finSumFinEquiv (.inl q)) : ZMod 1009) =
      (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) 0 q by decide +kernel) _
  · exact (show ∀ f : Fin 57, (pairResRow01422 (finSumFinEquiv (.inr f)) : ZMod 1009) =
      -Ntop1422 0 f by decide +kernel) _
#print axioms pair_row0_normalized1422
end RectangularH3.Case3aD8Gale
