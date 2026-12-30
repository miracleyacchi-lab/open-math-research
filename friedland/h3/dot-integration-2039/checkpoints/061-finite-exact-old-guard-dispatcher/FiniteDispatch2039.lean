import FinitePortNarrow2039

/-! Source-only exact dispatcher, not a proof of either finite port.
    No old scope or guard is redefined. Each paid predicate must be proved
    sound against original valid1160; coverage must consume ALL original
    Box193 premises. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.DotFiniteNarrow2039
open Reduction980

/-- The exact original finite-box guard implies a checked geometric branch. -/
def GuardedCover2039 (B P : Scope) : Prop :=
  ∀ a b r : ℕ, B a b r → literalFiniteWindow0031 a b r → Q193 a b r →
    (Nat.gcd a r ≤ 2 → ¬mixedCollisionShortHit1225 a b (smallRankHigh0225 a b r)) →
    ¬rosterOneMarkedHit0031 a b (smallRankHigh0225 a b r) →
    ¬rosterEitherMarkedHit1007 a b (smallRankHigh0225 a b r) →
    ¬rosterAnyMarkLongHit1019 a b (smallRankHigh0225 a b r) →
    P a b (smallRankHigh0225 a b r)

/-- Sound branch predicates may be combined without changing their types. -/
theorem validList2039 (ps : List Scope)
    (sound : ∀ P ∈ ps, valid1160 P) :
    valid1160 (fun a b c => ∃ P ∈ ps, P a b c) := by
  intro a b c st edge hit
  obtain ⟨P,hP,h⟩ := hit
  exact sound P hP st edge h

/-- Original trim1160 consumes a sound branch; literal coverage makes its
    exact remainder impossible. No numerical count of survivors is sufficient. -/
theorem box193_of_cover2039 {B P : Scope} (sound : valid1160 P)
    (cover : GuardedCover2039 B P) : Box193 B := by
  apply (trim1160 P B sound).mpr
  intro a b r rest w q mixed one either any
  exact (rest.2 (cover a b r rest.1 w q mixed one either any)).elim

/-- May close one finite port without changing the other. The pre1275
    high-window equivalence is already strictly checked, not an assumption. -/
theorem FA_of_cover2039 {P : Scope} (sound : valid1160 P)
    (cover : GuardedCover2039 (box1160 done1161 pendingFA) P) :
    Box193 PFA :=
  FA_pre1275_iff.mpr (box193_of_cover2039 sound cover)

theorem FB_of_cover2039 {P : Scope} (sound : valid1160 P)
    (cover : GuardedCover2039 (box1160 done1161 pendingFB) P) :
    Box193 PFB :=
  FB_pre1275_iff.mpr (box193_of_cover2039 sound cover)

/-- Exact end of the finite branch: two separately sound/covered old ports.
    This does not say anything about originalSecond. -/
theorem finite1275_of_cover2039 {PA PB : Scope}
    (soundA : valid1160 PA) (soundB : valid1160 PB)
    (coverA : GuardedCover2039 (box1160 done1161 pendingFA) PA)
    (coverB : GuardedCover2039 (box1160 done1161 pendingFB) PB) :
    finite1275 :=
  finite1275_intro (FA_of_cover2039 soundA coverA) (FB_of_cover2039 soundB coverB)

#print axioms validList2039
#print axioms box193_of_cover2039
#print axioms FA_of_cover2039
#print axioms FB_of_cover2039
#print axioms finite1275_of_cover2039
end RectangularH3.DotFiniteNarrow2039
