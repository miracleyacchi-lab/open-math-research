import ResearchVerification.Friedland.SquareH2.EvenReducedCertificate

/-! Linear-size finite checks for the same reduced coordinate enumeration.
The inverse is a witness, not an assumption about the input data. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedCoverInverse
open EvenLiteralCertificate EvenReducedCertificate
variable {r m : ℕ}

theorem covers_of_inverse (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m)
    (inv : Row m → Fin D.coords.size)
    (ha : ∀ i,active D.own.size (slope L D b hr) (coordAt D hm i))
    (hl : ∀ i,inv (coordAt D hm i)=i)
    (hh : ∀ q : Row m,active D.own.size (slope L D b hr) q →
      coordAt D hm (inv q)=q) :
    covers L D b hr hm := by
  refine ⟨ha,?_,?_⟩
  · intro i j h
    calc
      i = inv (coordAt D hm i) := (hl i).symm
      _ = inv (coordAt D hm j) := congrArg inv h
      _ = j := hl j
  · intro q h
    exact ⟨inv q,hh q h⟩

#print axioms covers_of_inverse
end ResearchVerification.Friedland.SquareH2.ReducedCoverInverse
