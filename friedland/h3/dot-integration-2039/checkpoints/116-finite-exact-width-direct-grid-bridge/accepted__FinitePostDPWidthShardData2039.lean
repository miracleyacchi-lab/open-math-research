import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY finite metadata combiner. Rank checks are intentionally
    sharded into small contiguous b-intervals, never one giant rank list.
    Metadata completeness is independent of mathematical old/paid soundness. -/
namespace RectangularH3.DotFiniteCoverage2039

/-- Local arithmetic certificate statement: each rank in each of these few
    width slices has at least one positively checked old/paid branch. -/
def widthBandCheck2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a lo hi : Nat) : Bool :=
  (closedRange2039 lo hi).all fun b =>
    (executableResidualSlice2039 keep wit rCap a b).all fun x => oldCheck x || paidCheck x

/-- Keep the proof field separate from metadata. Each actual checked shard
    can be saved independently before assembling the full width partition. -/
structure WidthShard2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap : Nat) where
  a : Nat
  lo : Nat
  hi : Nat
  checked : widthBandCheck2039 keep oldCheck paidCheck wit rCap a lo hi=true

def WidthShard2039.contains {keep oldCheck paidCheck wit rCap}
    (s : WidthShard2039 keep oldCheck paidCheck wit rCap) (a b : Nat) : Bool :=
  decide (s.a=a ∧ s.lo≤b ∧ b≤s.hi)

/-- Only WIDTH metadata is checked here (not rank arithmetic). A roster may
    overlap or contain redundant shards without affecting soundness. -/
def widthMetadataCheck2039 {keep oldCheck paidCheck wit rCap}
    (shards : List (WidthShard2039 keep oldCheck paidCheck wit rCap))
    (aLo aHi : Nat) (bCap : Nat → Nat) : Bool :=
  (closedRange2039 aLo aHi).all fun a =>
    (closedRange2039 a (bCap a)).all fun b =>
      shards.any fun s => s.contains a b

theorem widthShard_slice2039 {keep oldCheck paidCheck wit rCap}
    (s : WidthShard2039 keep oldCheck paidCheck wit rCap) {a b : Nat}
    (hs : s.contains a b=true) :
    (executableResidualSlice2039 keep wit rCap a b).all (fun x=>oldCheck x || paidCheck x)=true := by
  have hprop : s.a=a ∧ s.lo≤b ∧ b≤s.hi := of_decide_eq_true hs
  obtain ⟨eq,lo,hi⟩ := hprop
  have localCheck := s.checked
  unfold widthBandCheck2039 at localCheck
  have h := List.all_eq_true.mp localCheck b (mem_closedRange2039.mpr ⟨lo,hi⟩)
  simpa only [eq] using h

theorem widthMetadataCheck_sound2039 {keep oldCheck paidCheck wit rCap}
    {shards : List (WidthShard2039 keep oldCheck paidCheck wit rCap)}
    {aLo aHi a b : Nat} {bCap : Nat → Nat}
    (covered : widthMetadataCheck2039 shards aLo aHi bCap=true)
    (ha : aLo≤a) (na : a≤aHi) (ab : a≤b) (hb : b≤bCap a) :
    ∃ s ∈ shards, s.contains a b=true := by
  unfold widthMetadataCheck2039 at covered
  have h0 := List.all_eq_true.mp covered a (mem_closedRange2039.mpr ⟨ha,na⟩)
  have h1 := List.all_eq_true.mp h0 b (mem_closedRange2039.mpr ⟨ab,hb⟩)
  exact List.any_eq_true.mp h1

end RectangularH3.DotFiniteCoverage2039
