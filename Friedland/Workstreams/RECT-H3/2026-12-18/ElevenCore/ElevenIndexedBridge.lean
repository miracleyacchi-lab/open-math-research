import ElevenConcreteMinors
import ElevenMinorCertificate

namespace RectangularH3.ElevenCore

/-- Transport a square certificate along an exhaustive enumeration of the
unknowns. The row consequence remains an explicit proof obligation. -/
theorem ordered_full_rank_of_indexed_minor
    (n h m k N : ℕ) (diag : Bool)
    (selected : List ℕ)
    (C : Matrix (Fin N) (Fin N) F)
    (hC : C * concreteMinor n h m k N diag selected = 1)
    (e : Fin N → Unknown n h m)
    (he : Function.Surjective e)
    (hrows : ∀ Z : Fin (8*n-h) → Fin 8 → Fin m → F,
      OrderedKernel n h m k diag Z →
      (concreteMinor n h m k N diag selected).mulVec
        (fun i => Z (e i).1 (e i).2.1 (e i).2.2) = 0) :
    OrderedFullRank n h m k diag := by
  intro Z hZ
  have hz := kernel_zero_of_left_inverse
    (concreteMinor n h m k N diag selected) C hC
    (fun i => Z (e i).1 (e i).2.1 (e i).2.2) (hrows Z hZ)
  funext j u v
  obtain ⟨i, hi⟩ := he (j,u,v)
  have hv := congrFun hz i
  change Z (e i).1 (e i).2.1 (e i).2.2 = 0 at hv
  rw [hi] at hv
  exact hv

#print axioms ordered_full_rank_of_indexed_minor

end RectangularH3.ElevenCore
