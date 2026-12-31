import FAOldGuideV1_2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039

def faOldGuideWidthHit2039 (ps : List (WidthBoxProof2039 PostDPFA2039))
    (a b : Nat) : Bool :=
  ps.any fun p => decide (p.a=a ∧ p.b=b)

def faOldGuideWidthRemainder2039 (B : Scope)
    (ps : List (WidthBoxProof2039 PostDPFA2039)) : Scope :=
  fun a b r => B a b r ∧ faOldGuideWidthHit2039 ps a b=false

/-- Transport any already verified width proofs to the LATEST narrower FA scope.
No old check, physical rank, or width metadata certificate is reevaluated. -/
theorem faOldGuideWidthTrim2039 {B : Scope}
    (sub : ∀ {a b r : Nat}, B a b r → PostDPFA2039 a b r)
    (ps : List (WidthBoxProof2039 PostDPFA2039)) :
    Box193 B ↔ Box193 (faOldGuideWidthRemainder2039 B ps) := by
  constructor
  · intro h a b r raw
    exact h a b r raw.1
  · intro h a b r raw w q mixed one either any
    cases hit : faOldGuideWidthHit2039 ps a b with
    | false =>
      exact h a b r ⟨raw,hit⟩ w q mixed one either any
    | true =>
      unfold faOldGuideWidthHit2039 at hit
      obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hit
      have eq : p.a=a ∧ p.b=b := of_decide_eq_true hp
      exact p.proof a b r ⟨sub raw,eq.1.symm,eq.2.symm⟩ w q mixed one either any

#print axioms faOldGuideWidthTrim2039
end RectangularH3.DotFiniteNarrow2039
