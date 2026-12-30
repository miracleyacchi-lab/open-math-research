import FinitePostDPEnumeration2039

/-! SOURCE-ONLY exact per-width sharding of the finite enumeration. This avoids
    evaluating the huge global list to assemble coverage certificates. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- One (a,b) slice, using the same arithmetic rank interval, endpoint filter,
    and actual checked DP witness test as the global enumeration. -/
noncomputable def residualWidthRows2039 (wit : DPWitnessLookup2039) (rCap a b : Nat) : List RankRow2039 :=
  (((closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 rCap a b)).map
      fun r => (⟨a,b,r⟩ : RankRow2039)).filter endpointTest2039).filter
      (fun x => !(dpWitnessHit2039 wit x))

/-- Exact list-membership decomposition, not an equality of true residuals. -/
theorem mem_residualRows_slice2039 (wit : DPWitnessLookup2039)
    {aLo aHi rCap : Nat} {bCap : Nat → Nat} {x : RankRow2039}
    (h : x ∈ ((numericRows2039 aLo aHi bCap rCap).filter endpointTest2039).filter
      (fun y => !(dpWitnessHit2039 wit y))) :
    x.a ∈ closedRange2039 aLo aHi ∧
    x.b ∈ closedRange2039 x.a (bCap x.a) ∧
    x ∈ residualWidthRows2039 wit rCap x.a x.b := by
  obtain ⟨h0,hdp⟩ := List.mem_filter.mp h
  obtain ⟨hn,he⟩ := List.mem_filter.mp h0
  unfold numericRows2039 at hn
  obtain ⟨a,ha,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨b,hb,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨r,hr,e⟩ := List.mem_map.mp hn
  cases e
  refine ⟨ha,hb,?_⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,hr,rfl⟩,he⟩,hdp⟩

/-- One independently proved certificate per bounded A-width group suffices. -/
theorem guardedCoverA_of_width_slices2039 (wit : DPWitnessLookup2039) (P : Scope)
    (cover : ∀ a b : Nat, a ∈ closedRange2039 13 24 → b ∈ closedRange2039 a 64 →
      ∀ x ∈ residualWidthRows2039 wit 931 a b, ExactRowCover2039 PostDPFA2039 P x) :
    GuardedCover2039 PostDPFA2039 P := by
  apply guardedCoverA_of_residualRows2039 wit P
  intro x hx
  obtain ⟨ha,hb,hr⟩ := mem_residualRows_slice2039 wit (aLo:=13) (aHi:=24)
    (rCap:=931) (bCap:=fun _ => 64) hx
  exact cover x.a x.b ha hb x hr

/-- One independently proved certificate per bounded B-width group suffices. -/
theorem guardedCoverB_of_width_slices2039 (wit : DPWitnessLookup2039) (P : Scope)
    (cover : ∀ a b : Nat, a ∈ closedRange2039 25 47 →
      b ∈ closedRange2039 a (min 187 (4*a-1)) →
      ∀ x ∈ residualWidthRows2039 wit 5556 a b, ExactRowCover2039 PostDPFB2039 P x) :
    GuardedCover2039 PostDPFB2039 P := by
  apply guardedCoverB_of_residualRows2039 wit P
  intro x hx
  obtain ⟨ha,hb,hr⟩ := mem_residualRows_slice2039 wit (aLo:=25) (aHi:=47)
    (rCap:=5556) (bCap:=fun a => min 187 (4*a-1)) hx
  exact cover x.a x.b ha hb x hr

#print axioms mem_residualRows_slice2039
#print axioms guardedCoverA_of_width_slices2039
#print axioms guardedCoverB_of_width_slices2039
end RectangularH3.DotFiniteNarrow2039
