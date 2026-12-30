import FinitePostDPExecutableArithmetic2039
import FinitePostDPEnumeration2039

/-! SOURCE-ONLY exact executable checker equality, row necessity, and
    local certificate dispatcher. No computed table and no closure here. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Exact L helper comparison needed at both endpoints. -/
theorem LNumeric_eq2039 (a b : Nat) : LNumeric2039 a b = L a b := rfl

/-- Both endpoint expressions must compare against actual 0225 definitions.
    This is an explicit kernel proof obligation, never an empirical equality. -/
theorem rankLowNumeric_eq2039 (a b r : Nat) :
    rankLowNumeric2039 a b r = smallRankLow0225 a b r := rfl

/-- `smallRankHigh0225` uses the actual `Upper` helper. Audit its exact
    kernel definition too, not merely the formula on bounded candidates. -/
theorem upperNumeric_eq2039 (a b : Nat) : (a-1)*(b-1) = Upper a b := rfl

theorem rankHighNumeric_eq2039 (a b r : Nat) :
    rankHighNumeric2039 a b r = smallRankHigh0225 a b r := by
  unfold rankHighNumeric2039 smallRankHigh0225
  rw [upperNumeric_eq2039,LNumeric_eq2039]

/-- All three pure helpers are checked against their actual accepted selected
    declarations. No `native_decide` or alternate unchecked Boolean. -/
theorem dpScanNumeric_eq2039 : dpScanNumeric2039 = RectangularH3.V24Central.DP29.scan := rfl

theorem dpLaneNumeric_eq2039 : dpLaneNumeric2039 = RectangularH3.V24Central.DP29.lane := rfl

theorem dpFastNumeric_eq2039 : dpFastNumeric2039 = RectangularH3.V24Central.DP29.fast := by
  funext a b c k w
  unfold dpFastNumeric2039 RectangularH3.V24Central.DP29.fast
  rw [dpScanNumeric_eq2039,dpLaneNumeric_eq2039]

theorem endpointNumeric_eq2039 (x : RankRow2039) :
    endpointNumeric2039 x = endpointTest2039 x := by
  first
  | rfl
  | unfold endpointNumeric2039 endpointTest2039
    rw [rankLowNumeric_eq2039,rankHighNumeric_eq2039,LNumeric_eq2039]

theorem dpHitNumeric_eq2039 (wit : ExecutableDPWitness2039) (x : RankRow2039) :
    dpHitNumeric2039 wit x = dpWitnessHit2039 wit x := by
  first
  | rfl
  | unfold dpHitNumeric2039 dpWitnessHit2039
    cases h : wit x with
    | none => simp [h]
    | some z =>
        rcases z with ⟨k,w⟩
        simp [h,dpFastNumeric_eq2039,rankHighNumeric_eq2039]

theorem dpHitNumeric_sound2039 (wit : ExecutableDPWitness2039) (x : RankRow2039)
    (paid : dpHitNumeric2039 wit x=true) :
    paidFB_DP29 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  rw [dpHitNumeric_eq2039] at paid
  exact dpWitnessHit_sound2039 wit x paid

/-- No negative conclusion about DP29 from a false numeric hit. Only a
    certified positive hit contradicts the exact old post-DP nonhit guard. -/
theorem dpHitNumeric_nonhit2039 {B : Scope} (wit : ExecutableDPWitness2039)
    {a b r : Nat} (p : box1160 paidFB_DP29 B a b r) :
    dpHitNumeric2039 wit ⟨a,b,r⟩=false := by
  cases h : dpHitNumeric2039 wit ⟨a,b,r⟩ with
  | false => rfl
  | true => exact (p.2 (dpHitNumeric_sound2039 wit ⟨a,b,r⟩ h)).elim

theorem endpointNumeric_of_window2039 {a b r : Nat} (w : literalFiniteWindow0031 a b r) :
    endpointNumeric2039 ⟨a,b,r⟩=true := by
  obtain ⟨_,_,_,_,interval,_,seam,_⟩ := w
  rw [endpointNumeric_eq2039]
  exact decide_eq_true ⟨interval,seam⟩

/-- Necessary executable FA slice membership, with only an independently
    justified optional keep filter; every literal Box193 premise survives
    unchanged in the consumer. -/
theorem mem_executableSliceA2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039) {a b r : Nat}
    (p : PostDPFA2039 a b r) (w : literalFiniteWindow0031 a b r)
    (necessary : keep ⟨a,b,r⟩=true) :
    (⟨a,b,r⟩ : RankRow2039) ∈ executableResidualSlice2039 keep wit 931 a b := by
  have cap := (fa_width2039 p.1).2.2.2
  exact mem_executableResidualSlice2039 keep wit cap (area1118 w) w.2.2.2.2.2.2.2
    (endpointNumeric_of_window2039 w) necessary (dpHitNumeric_nonhit2039 wit p)

theorem mem_executableSliceB2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039) {a b r : Nat}
    (p : PostDPFB2039 a b r) (w : literalFiniteWindow0031 a b r)
    (necessary : keep ⟨a,b,r⟩=true) :
    (⟨a,b,r⟩ : RankRow2039) ∈ executableResidualSlice2039 keep wit 5556 a b := by
  have cap := (fb_width_postDP2039 p).2.2.2.2
  exact mem_executableResidualSlice2039 keep wit cap (area1118 w) w.2.2.2.2.2.2.2
    (endpointNumeric_of_window2039 w) necessary (dpHitNumeric_nonhit2039 wit p)

/-- Practical local certificate format: a row is either certified impossible
    under the exact guard or positively covered by the actual paid predicate.
    Failed positive lookup or failed old witness never implies exclusion. -/
theorem executableSliceCover_of_partition2039 {B P : Scope}
    (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039) (oldCheck paidCheck : RankRow2039 → Bool)
    {rCap a b : Nat}
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 B x)
    (paidSound : ∀ x, paidCheck x=true → P x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (cert : (executableResidualSlice2039 keep wit rCap a b).all
      (fun x => oldCheck x || paidCheck x)=true) :
    ∀ x ∈ executableResidualSlice2039 keep wit rCap a b, ExactRowCover2039 B P x := by
  apply all_slice_rows2039 (fun x => oldCheck x || paidCheck x) keep wit
  · intro x h
    rcases Bool.or_eq_true.mp h with h|h
    · exact rowCovered_of_excluded2039 (oldSound x h)
    · exact rowCovered_of_positive2039 (paidSound x h)
  · exact cert

/-- One actual certificate per bounded width slice, with all guards unchanged. -/
theorem guardedCoverA_of_executableSlices2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039) (P : Scope)
    (keepNecessary : ∀ {a b r : Nat}, PostDPFA2039 a b r → literalFiniteWindow0031 a b r → keep ⟨a,b,r⟩=true)
    (cover : ∀ a b : Nat, 13≤a → a≤24 → a≤b → b≤64 →
      ∀ x ∈ executableResidualSlice2039 keep wit 931 a b, ExactRowCover2039 PostDPFA2039 P x) :
    GuardedCover2039 PostDPFA2039 P := by
  intro a b r p w q mixed one either any
  obtain ⟨ha,na,hb,_⟩ := fa_width2039 p.1
  exact cover a b ha na w.2.1 hb ⟨a,b,r⟩ (mem_executableSliceA2039 keep wit p w (keepNecessary p w))
    ⟨p,w,q,mixed,one,either,any⟩

theorem guardedCoverB_of_executableSlices2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039) (P : Scope)
    (keepNecessary : ∀ {a b r : Nat}, PostDPFB2039 a b r → literalFiniteWindow0031 a b r → keep ⟨a,b,r⟩=true)
    (cover : ∀ a b : Nat, 25≤a → a≤47 → a≤b → b<4*a → b≤187 →
      ∀ x ∈ executableResidualSlice2039 keep wit 5556 a b, ExactRowCover2039 PostDPFB2039 P x) :
    GuardedCover2039 PostDPFB2039 P := by
  intro a b r p w q mixed one either any
  obtain ⟨ha,na,ratio,hb,_⟩ := fb_width_postDP2039 p
  exact cover a b ha na w.2.1 ratio hb ⟨a,b,r⟩ (mem_executableSliceB2039 keep wit p w (keepNecessary p w))
    ⟨p,w,q,mixed,one,either,any⟩

/-- Closure requires both actual paid soundness proofs and complete local
    coverage. The executable checker and cuts alone do not give these. -/
theorem finite1275_of_executableSlices2039 (keepA keepB : RankRow2039 → Bool) (wa wb : ExecutableDPWitness2039)
    (PA PB : Scope) (soundA : valid1160 PA) (soundB : valid1160 PB)
    (necessaryA : ∀ {a b r : Nat}, PostDPFA2039 a b r → literalFiniteWindow0031 a b r → keepA ⟨a,b,r⟩=true)
    (necessaryB : ∀ {a b r : Nat}, PostDPFB2039 a b r → literalFiniteWindow0031 a b r → keepB ⟨a,b,r⟩=true)
    (coverA : ∀ a b : Nat, 13≤a → a≤24 → a≤b → b≤64 →
      ∀ x ∈ executableResidualSlice2039 keepA wa 931 a b, ExactRowCover2039 PostDPFA2039 PA x)
    (coverB : ∀ a b : Nat, 25≤a → a≤47 → a≤b → b<4*a → b≤187 →
      ∀ x ∈ executableResidualSlice2039 keepB wb 5556 a b, ExactRowCover2039 PostDPFB2039 PB x) :
    finite1275 := by
  apply trimFinite1275_BothDP29.mpr
  exact ⟨box193_of_cover2039 soundA (guardedCoverA_of_executableSlices2039 keepA wa PA necessaryA coverA),
    box193_of_cover2039 soundB (guardedCoverB_of_executableSlices2039 keepB wb PB necessaryB coverB)⟩

#print axioms LNumeric_eq2039
#print axioms rankLowNumeric_eq2039
#print axioms upperNumeric_eq2039
#print axioms rankHighNumeric_eq2039
#print axioms dpScanNumeric_eq2039
#print axioms dpLaneNumeric_eq2039
#print axioms dpFastNumeric_eq2039
#print axioms endpointNumeric_eq2039
#print axioms dpHitNumeric_eq2039
#print axioms dpHitNumeric_sound2039
#print axioms dpHitNumeric_nonhit2039
#print axioms endpointNumeric_of_window2039
#print axioms mem_executableSliceA2039
#print axioms mem_executableSliceB2039
#print axioms executableSliceCover_of_partition2039
#print axioms guardedCoverA_of_executableSlices2039
#print axioms guardedCoverB_of_executableSlices2039
#print axioms finite1275_of_executableSlices2039
end RectangularH3.DotFiniteNarrow2039
