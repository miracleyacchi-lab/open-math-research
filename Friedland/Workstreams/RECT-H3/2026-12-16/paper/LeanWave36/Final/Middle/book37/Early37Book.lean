import Early37Indexed
import Early37Table

namespace RectangularH3.Middle37
open Middle29 Middle36.Census SplitBatch27.Upper35

def ribbons : Router where
  test a b c := Sample.rows.any (Sample.inRange a b c)
  correct _ _ _ _ h := Sample.found h

theorem exact_with_ribbons : H3Exact ↔
    ∀ a b c, Strict a b c → ribbons.hit a b c=false →
      GridSpan a b c (expected a b c) := ribbons.official

theorem key_filter {a b : ℕ} (hw : Wing a b) :
    DeficitEnds a b ↔ ∀ d∈ribbons.pending a b,
      GridSpan a b (endFor a b d) (expected a b (endFor a b d)) :=
  ribbons.pending_iff hw

/-- Computational accounting only. Count endpoint rows which survive
the prior check37. The theorem above is independent of this statistic. -/
def auditRow (i : Counter) (a b lo hi r : ℕ) :=
  let d := a*b-r
  let w := hi-lo+1
  if decide (d≤3*b ∧ BaseKey a b d ∧ endFor a b d=hi ∧ weight a b d=w) then
    let j := {i with started:=i.started+1, allLengths:=i.allLengths+w}
    if check37 a b hi then j
    else {j with pending:=j.pending+1,pendingLengths:=j.pendingLengths+w}
  else i

#print axioms ribbons
#print axioms exact_with_ribbons
#print axioms key_filter
#eval Sample.rows.foldl (fun i x => auditRow i x.a x.b x.lo x.hi x.r) ({} : Counter)
end RectangularH3.Middle37
