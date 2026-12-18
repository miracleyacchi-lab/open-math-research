import ElevenEquations
import ElevenRankCertificate

namespace RectangularH3.ElevenCore

abbrev Unknown (n h m : ℕ) := Fin (8*n-h) × Fin 8 × Fin m

/-- A matrix certificate can discharge the original homogeneous equations
once each matrix row has been identified with a consequence of those equations. -/
theorem ordered_full_rank_of_certificate
    (n h m k : ℕ) (diag : Bool)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Unknown n h m) F)
    (C : Matrix (Unknown n h m) κ F)
    (hCA : C * A = 1)
    (hrows : ∀ Z : Fin (8*n-h) → Fin 8 → Fin m → F,
      OrderedKernel n h m k diag Z →
      A.mulVec (fun p : Unknown n h m => Z p.1 p.2.1 p.2.2) = 0) :
    OrderedFullRank n h m k diag := by
  intro Z hZ
  have hz := kernel_zero_of_left_inverse A C hCA
    (fun p : Unknown n h m => Z p.1 p.2.1 p.2.2) (hrows Z hZ)
  funext j u v
  exact congrFun hz (j,u,v)

#print axioms ordered_full_rank_of_certificate

end RectangularH3.ElevenCore
