import FAWidth13x21DPData2039
import FinitePostDPOneWidthChunk2039
import FinitePostDPOldArithmetic2039

/-! SOURCE-ONLY exact local proof template. The extracted DP proposals are
    rechecked by the accepted actual checker; candidate old negatives and
    candidate new positives do not supply proofs. Every `verified` argument
    is the real local arithmetic `.all=true` obligation, NOT a theorem here. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.DotWidth13x212039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039

def chunkCheck2039 (oldCheck paidCheck : RankRow2039 → Bool) : Bool :=
  (executableResidualSlice2039 oldArithmeticNumeric2039 dpLookup2039 931 13 21).all
    (fun x=>oldCheck x || paidCheck x)

/-- Proof record for just this width; use the actual local arithmetic proof
    only after all soundness ingredients are available. -/
def chunkShard2039 (oldCheck paidCheck : RankRow2039 → Bool)
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 :=
  oneWidthShard2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 13 21 verified

/-- Actual local GuardedCover, not a claim of full global FA coverage. -/
theorem chunkGuardedCover2039 (P : Scope) (oldCheck paidCheck : RankRow2039 → Bool)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (paidSound : ∀ x, paidCheck x=true → P x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    GuardedCover2039 (AtWidth2039 PostDPFA2039 13 21) P :=
  guardedCover_of_oneWidthChunk2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 13 21
    (fun _ raw w=>mem_executableSliceA2039 oldArithmeticNumeric2039 dpLookup2039 raw w
      (oldArithmeticNumeric_of_postFA2039 raw w)) oldSound paidSound verified

/-- Preferred direct-grid route for actual new conditional row proofs. -/
theorem chunkBox1932039 (oldCheck paidCheck : RankRow2039 → Bool)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    Box193 (AtWidth2039 PostDPFA2039 13 21) :=
  box193_of_oneWidthGridChunk2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 13 21
    (fun _ raw w=>mem_executableSliceA2039 oldArithmeticNumeric2039 dpLookup2039 raw w
      (oldArithmeticNumeric_of_postFA2039 raw w)) oldSound paidSound verified

#print axioms chunkShard2039
#print axioms chunkGuardedCover2039
#print axioms chunkBox1932039
end RectangularH3.DotFiniteNarrow2039.DotWidth13x212039
