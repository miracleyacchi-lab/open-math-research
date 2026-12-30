import FinitePostDPDirectGridShards2039

/-! SOURCE-ONLY roster interface for actual independently proved rows.
    A candidate tuple or an arithmetic success alone cannot construct a
    certificate: its proof field must be supplied in the original guard.
    Small per-width rosters avoid a giant global table. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

structure GridRowCertificate2039 (B : Scope) where
  row : RankRow2039
  proof : ExactGridRowCover2039 B row

structure ExcludedRowCertificate2039 (B : Scope) where
  row : RankRow2039
  proof : ¬ExactRowGuard2039 B row

/-- Only exact row equality is computed. Proofs are erased; they remain
    available to the soundness theorem. Missing row never implies exclusion. -/
def gridRosterCheck2039 {B : Scope} (rs : List (GridRowCertificate2039 B))
    (x : RankRow2039) : Bool := rs.any fun z => decide (z.row=x)

def excludedRosterCheck2039 {B : Scope} (rs : List (ExcludedRowCertificate2039 B))
    (x : RankRow2039) : Bool := rs.any fun z => decide (z.row=x)

theorem gridRosterCheck_sound2039 {B : Scope} (rs : List (GridRowCertificate2039 B))
    (x : RankRow2039) (hit : gridRosterCheck2039 rs x=true) : ExactGridRowCover2039 B x := by
  unfold gridRosterCheck2039 at hit
  obtain ⟨z,_,h⟩ := List.any_eq_true.mp hit
  have eq : z.row=x := of_decide_eq_true h
  exact eq ▸ z.proof

theorem excludedRosterCheck_sound2039 {B : Scope} (rs : List (ExcludedRowCertificate2039 B))
    (x : RankRow2039) (hit : excludedRosterCheck2039 rs x=true) : ¬ExactRowGuard2039 B x := by
  unfold excludedRosterCheck2039 at hit
  obtain ⟨z,_,h⟩ := List.any_eq_true.mp hit
  have eq : z.row=x := of_decide_eq_true h
  exact eq ▸ z.proof

/-- An actual unconditional literal GridSpan proof fits a roster directly. -/
def gridCertificate_of_literal2039 (B : Scope) (x : RankRow2039)
    (p : GridSpan x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) : GridRowCertificate2039 B :=
  ⟨x,fun _=>p⟩

/-- Actual window-conditioned complex proof, without strengthening to a
    global paid predicate. -/
def gridCertificate_of_span2039 (B : Scope) (x : RankRow2039)
    (p : ExactRowGuard2039 B x → SpanAt x.a x.b (smallRankHigh0225 x.a x.b x.r)) : GridRowCertificate2039 B :=
  ⟨x,exactGridRow_of_span2039 p⟩

#print axioms gridRosterCheck_sound2039
#print axioms excludedRosterCheck_sound2039
#print axioms gridCertificate_of_literal2039
#print axioms gridCertificate_of_span2039
end RectangularH3.DotFiniteNarrow2039
