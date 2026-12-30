import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY optional short-circuit checker transport. Does not build a
    residual list before finding a bad row. True means exactly enough to
    supply the existing local slice `.all check` obligation; false says
    only this sufficient checker failed. No unchecked proof. -/
namespace RectangularH3.DotFiniteCoverage2039

def rowShardPass2039 (keep check : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (x : RankRow2039) : Bool :=
  if endpointNumeric2039 x && keep x then
    if dpHitNumeric2039 wit x then true else check x
  else true

def widthShardPass2039 (keep check : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a b : Nat) : Bool :=
  (closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 rCap a b)).all
    fun r => rowShardPass2039 keep check wit ⟨a,b,r⟩

/-- Existing proof consumers can use the faster certificate without any
    alteration to the rank list or mathematical proof obligation. -/
theorem widthShardPass_sound2039 (keep check : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) {rCap a b : Nat}
    (verified : widthShardPass2039 keep check wit rCap a b=true) :
    (executableResidualSlice2039 keep wit rCap a b).all check=true := by
  apply List.all_eq_true.mpr
  intro x hx
  unfold executableResidualSlice2039 at hx
  obtain ⟨h0,hdp⟩ := List.mem_filter.mp hx
  obtain ⟨hm,hkeep⟩ := List.mem_filter.mp h0
  obtain ⟨r,hr,e⟩ := List.mem_map.mp hm
  cases e
  have hd : dpHitNumeric2039 wit ⟨a,b,r⟩=false := by
    cases h : dpHitNumeric2039 wit ⟨a,b,r⟩ with
    | false => rfl
    | true => simp [h] at hdp
  unfold widthShardPass2039 at verified
  have h := List.all_eq_true.mp verified r hr
  unfold rowShardPass2039 at h
  rw [hkeep,hd] at h
  exact h

#print axioms widthShardPass_sound2039
end RectangularH3.DotFiniteCoverage2039
