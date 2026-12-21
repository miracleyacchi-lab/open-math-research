import D8PairRow01445
import D8GalePairBasis1422
import Mathlib.Data.Matrix.Basic
namespace RectangularH3.Case3aD8Gale
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem residues_normalized (p : Fin 437 ⊕ Fin 57) :
    (pairRes01445 ((@finSumFinEquiv 437 57) p) : ZMod 1009) =
      p.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) 0 q)
        (fun f => -Ntop1422 0 f) := by
  cases p
  · exact (show ∀ q : Fin 437, (pairRes01445 ((@finSumFinEquiv 437 57) (.inl q)) : ZMod 1009) =
      (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) 0 q by decide +kernel) _
  · exact (show ∀ f : Fin 57, (pairRes01445 ((@finSumFinEquiv 437 57) (.inr f)) : ZMod 1009) =
      -Ntop1422 0 f by decide +kernel) _

theorem pair_row0_normalized1445 (p : Fin 437 ⊕ Fin 57) :
    (∑ t, (pairInv01445 t : ZMod 1009) * (PN t ((@finSumFinEquiv 437 57) p) : ZMod 1009)) =
      p.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) 0 q)
        (fun f => -Ntop1422 0 f) :=
  (pair_row_0_physical1445 ((@finSumFinEquiv 437 57) p)).trans (residues_normalized p)
#print axioms pair_row0_normalized1445
end RectangularH3.Case3aD8Gale
