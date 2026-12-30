import FinitePostDPOneWidthChunk2039
import FinitePostDPOldArithmetic2039

/-! SOURCE ONLY heterogeneous rank SUBinterval proof records. Each band may
use a different DP lookup, oldSound and paidSound, and a small local kernel
certificate. All seven original Box193 premises are retained. The metadata
check only compares interval endpoints; no residual enumeration or geometry
is inferred from an unchecked table. Existing whole-width aggregation stays
unchanged once a local width Box193 is proved. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- One row of a bounded rank band. If a necessary original endpoint or
keep predicate fails, or an actual checked DP witness hits, the original
post-DP guard cannot hold. Otherwise require a sound old or paid positive.
No residual list or full width is built before testing this row. -/
def rankBandRowCheck2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (x : RankRow2039) : Bool :=
  if endpointNumeric2039 x && keep x then
    if dpHitNumeric2039 wit x then true else oldCheck x || paidCheck x
  else true

def rankBandCheck2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (a b lo hi : Nat) : Bool :=
  (closedRange2039 lo hi).all fun r =>
    rankBandRowCheck2039 keep oldCheck paidCheck wit ⟨a,b,r⟩

/-- A proved band record stores the actual guarded GridSpan result at
fixed a,b, not an assumed same checker function across different bands. -/
structure RankBandProof2039 (B : Scope) (a b : Nat) where
  lo : Nat
  hi : Nat
  cover : ∀ r, lo≤r → r≤hi → ExactGridRowCover2039 B ⟨a,b,r⟩

/-- Exact local positive soundness; the new small band check does not
replace the old original guards or infer anything from a false lookup. -/
theorem rankBand_cover_of_check2039 {P : Scope}
    (keep oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (a b lo hi : Nat)
    (necessary : ∀ {r}, box1160 paidFB_DP29 P a b r → literalFiniteWindow0031 a b r →
      keep ⟨a,b,r⟩=true)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 (box1160 paidFB_DP29 P) x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 (box1160 paidFB_DP29 P) x)
    (cert : rankBandCheck2039 keep oldCheck paidCheck wit a b lo hi=true) :
    ∀ r, lo≤r → r≤hi → ExactGridRowCover2039 (box1160 paidFB_DP29 P) ⟨a,b,r⟩ := by
  intro r lr rh guard
  have ep : endpointNumeric2039 ⟨a,b,r⟩=true := endpointNumeric_of_window2039 guard.2.1
  have kp : keep ⟨a,b,r⟩=true := necessary guard.1 guard.2.1
  have dp : dpHitNumeric2039 wit ⟨a,b,r⟩=false := dpHitNumeric_nonhit2039 wit guard.1
  unfold rankBandCheck2039 at cert
  have v := List.all_eq_true.mp cert r (mem_closedRange2039.mpr ⟨lr,rh⟩)
  have hit : (oldCheck ⟨a,b,r⟩ || paidCheck ⟨a,b,r⟩)=true := by
    simpa [rankBandRowCheck2039,ep,kp,dp] using v
  rcases (Bool.or_eq_true _ _).mp hit with h|h
  · exact (oldSound _ h guard).elim
  · exact paidSound _ h guard

def rankBandProof_of_check2039 {P : Scope}
    (keep oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (a b lo hi : Nat)
    (necessary : ∀ {r}, box1160 paidFB_DP29 P a b r → literalFiniteWindow0031 a b r →
      keep ⟨a,b,r⟩=true)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 (box1160 paidFB_DP29 P) x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 (box1160 paidFB_DP29 P) x)
    (cert : rankBandCheck2039 keep oldCheck paidCheck wit a b lo hi=true) :
    RankBandProof2039 (box1160 paidFB_DP29 P) a b :=
  ⟨lo,hi,rankBand_cover_of_check2039 (P:=P) keep oldCheck paidCheck wit a b lo hi necessary oldSound paidSound cert⟩

/-- Specializations retain the accepted original necessary old arithmetic
filter; each local certificate and its genuine proof records are independent. -/
def rankBandProofA2039
    (oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (a b lo hi : Nat)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (cert : rankBandCheck2039 oldArithmeticNumeric2039 oldCheck paidCheck wit a b lo hi=true) :
    RankBandProof2039 PostDPFA2039 a b :=
  rankBandProof_of_check2039 (P:=PFA) oldArithmeticNumeric2039 oldCheck paidCheck wit a b lo hi
    (fun p w=>oldArithmeticNumeric_of_postFA2039 p w) oldSound paidSound cert

def rankBandProofB2039
    (oldCheck paidCheck : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (a b lo hi : Nat)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFB2039 x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFB2039 x)
    (cert : rankBandCheck2039 oldArithmeticNumeric2039 oldCheck paidCheck wit a b lo hi=true) :
    RankBandProof2039 PostDPFB2039 a b :=
  rankBandProof_of_check2039 (P:=PFB) oldArithmeticNumeric2039 oldCheck paidCheck wit a b lo hi
    (fun p w=>oldArithmeticNumeric_of_postFB2039 p w) oldSound paidSound cert

/-- Cheap independent metadata only, unrelated to the potentially expensive
DP/old/paid checking per band; overlaps and arbitrary band order are safe. -/
def rankBandMetadataCheck2039 {B : Scope} {a b : Nat}
    (bands : List (RankBandProof2039 B a b)) (lo hi : Nat) : Bool :=
  (closedRange2039 lo hi).all fun r =>
    bands.any fun s=>decide (s.lo≤r ∧ r≤s.hi)

theorem rankBandMetadata_sound2039 {B : Scope} {a b lo hi : Nat}
    (bands : List (RankBandProof2039 B a b))
    (cert : rankBandMetadataCheck2039 bands lo hi=true)
    {r : Nat} (lr : lo≤r) (rh : r≤hi) : ExactGridRowCover2039 B ⟨a,b,r⟩ := by
  unfold rankBandMetadataCheck2039 at cert
  have hit := List.all_eq_true.mp cert r (mem_closedRange2039.mpr ⟨lr,rh⟩)
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hit
  have bounds := of_decide_eq_true hs
  exact s.cover r bounds.1 bounds.2

/-- Exact original rank interval, derived from the existing literal window
area/high guards and actual scope rank cap, not a candidate roster. -/
theorem literalWindow_rankBandBounds2039 {a b r rCap : Nat}
    (cap : r≤rCap) (w : literalFiniteWindow0031 a b r) :
    rowRankLow2039 a b≤r ∧ r≤rowRankHigh2039 rCap a b := by
  have area : a*b<2*r := area1118 w
  have high : 3*b<a*b-r := w.2.2.2.2.2.2.2
  have hd : a*b/2<r := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    (by simpa [Nat.mul_comm] using area)
  constructor
  · unfold rowRankLow2039
    omega
  · unfold rowRankHigh2039
    exact Nat.le_min.mpr ⟨cap,by omega⟩

/-- Actual one-width restricted Box193 from heterogeneous rank bands.
The cap and all literal old guards are unchanged. No new `valid1160` cut. -/
theorem box193_of_rankBandMetadata2039 {B : Scope}
    (a b rCap : Nat) (bands : List (RankBandProof2039 B a b))
    (cap : ∀ {r}, B a b r → r≤rCap)
    (cert : rankBandMetadataCheck2039 bands (rowRankLow2039 a b) (rowRankHigh2039 rCap a b)=true) :
    Box193 (AtWidth2039 B a b) := by
  intro x y r restricted w q mixed one either any
  obtain ⟨h,hx,hy⟩ := restricted
  subst x
  subst y
  obtain ⟨lr,rh⟩ := literalWindow_rankBandBounds2039 (cap h) w
  exact rankBandMetadata_sound2039 bands cert lr rh ⟨h,w,q,mixed,one,either,any⟩

theorem box193A_of_rankBandMetadata2039 (a b : Nat)
    (bands : List (RankBandProof2039 PostDPFA2039 a b))
    (cert : rankBandMetadataCheck2039 bands (rowRankLow2039 a b) (rowRankHigh2039 931 a b)=true) :
    Box193 (AtWidth2039 PostDPFA2039 a b) :=
  box193_of_rankBandMetadata2039 a b 931 bands
    (fun h=>(fa_width2039 h.1).2.2.2) cert

theorem box193B_of_rankBandMetadata2039 (a b : Nat)
    (bands : List (RankBandProof2039 PostDPFB2039 a b))
    (cert : rankBandMetadataCheck2039 bands (rowRankLow2039 a b) (rowRankHigh2039 5556 a b)=true) :
    Box193 (AtWidth2039 PostDPFB2039 a b) :=
  box193_of_rankBandMetadata2039 a b 5556 bands
    (fun h=>(fb_width_postDP2039 h).2.2.2.2) cert

#print axioms rankBand_cover_of_check2039
#print axioms rankBandProof_of_check2039
#print axioms rankBandProofA2039
#print axioms rankBandProofB2039
#print axioms rankBandMetadata_sound2039
#print axioms literalWindow_rankBandBounds2039
#print axioms box193_of_rankBandMetadata2039
#print axioms box193A_of_rankBandMetadata2039
#print axioms box193B_of_rankBandMetadata2039
end RectangularH3.DotFiniteNarrow2039
