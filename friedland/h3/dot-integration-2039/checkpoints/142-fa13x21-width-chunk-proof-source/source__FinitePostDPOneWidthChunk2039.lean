import FinitePostDPDirectGridShards2039

/-! SOURCE-ONLY practical local certificate consumer. It proves precisely a
    single width restriction of the actual Box193 / GuardedCover statement,
    not the entire FA/FB scope. Arithmetic `.all=true` and exact original
    old/new branch soundness remain explicit hypotheses. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Exact width restriction of the original Scope, no alteration to any
    underlying old residual predicates. -/
def AtWidth2039 (B : Scope) (a0 b0 : Nat) : Scope :=
  fun a b r => B a b r ∧ a=a0 ∧ b=b0

/-- A single independently checked width can be used by the accepted
    global metadata mechanism as a width-shard record with lo=hi=b. -/
theorem oneWidthBand_of_slice2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a b : Nat)
    (cert : (executableResidualSlice2039 keep wit rCap a b).all
      (fun x=>oldCheck x || paidCheck x)=true) :
    widthBandCheck2039 keep oldCheck paidCheck wit rCap a b b=true := by
  unfold widthBandCheck2039
  apply List.all_eq_true.mpr
  intro b' hb
  obtain ⟨lo,hi⟩ := mem_closedRange2039.mp hb
  have eq : b'=b := by omega
  subst b'
  exact cert

def oneWidthShard2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a b : Nat)
    (cert : (executableResidualSlice2039 keep wit rCap a b).all
      (fun x=>oldCheck x || paidCheck x)=true) : WidthShard2039 keep oldCheck paidCheck wit rCap :=
  ⟨a,b,b,oneWidthBand_of_slice2039 keep oldCheck paidCheck wit rCap a b cert⟩

/-- Single-width GuardedCover: every original exact guard retained. The
    Boolean branch predicate may come from independently verified old or
    paid proof records; no candidate ledger can fill those proof arguments. -/
theorem guardedCover_of_oneWidthChunk2039 {B P : Scope}
    (keep oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (rCap a0 b0 : Nat)
    (memRow : ∀ r, B a0 b0 r → literalFiniteWindow0031 a0 b0 r →
      (⟨a0,b0,r⟩ : RankRow2039) ∈ executableResidualSlice2039 keep wit rCap a0 b0)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 B x)
    (paidSound : ∀ x, paidCheck x=true → P x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (cert : (executableResidualSlice2039 keep wit rCap a0 b0).all
      (fun x=>oldCheck x || paidCheck x)=true) : GuardedCover2039 (AtWidth2039 B a0 b0) P := by
  intro a b r restricted w q mixed one either any
  obtain ⟨raw,ea,eb⟩ := restricted
  subst a
  subst b
  exact executableSliceCover_of_partition2039 keep wit oldCheck paidCheck oldSound paidSound cert
    ⟨a0,b0,r⟩ (memRow r raw w) ⟨raw,w,q,mixed,one,either,any⟩

/-- Direct actual GridSpan version avoids requiring an unnecessary global
    valid1160 P when a new proof is specific to the exact original row. -/
theorem box193_of_oneWidthGridChunk2039 {B : Scope}
    (keep oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (rCap a0 b0 : Nat)
    (memRow : ∀ r, B a0 b0 r → literalFiniteWindow0031 a0 b0 r →
      (⟨a0,b0,r⟩ : RankRow2039) ∈ executableResidualSlice2039 keep wit rCap a0 b0)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 B x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 B x)
    (cert : (executableResidualSlice2039 keep wit rCap a0 b0).all
      (fun x=>oldCheck x || paidCheck x)=true) : Box193 (AtWidth2039 B a0 b0) := by
  intro a b r restricted w q mixed one either any
  obtain ⟨raw,ea,eb⟩ := restricted
  subst a
  subst b
  exact executableSliceGrid_of_partition2039 keep wit oldCheck paidCheck oldSound paidSound cert
    ⟨a0,b0,r⟩ (memRow r raw w) ⟨raw,w,q,mixed,one,either,any⟩

#print axioms oneWidthBand_of_slice2039
#print axioms oneWidthShard2039
#print axioms guardedCover_of_oneWidthChunk2039
#print axioms box193_of_oneWidthGridChunk2039
end RectangularH3.DotFiniteNarrow2039
