import FinitePostDPScanVNumeric2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY original semantic equality and exact Hall arithmetic gate
    transport. Uses NO new Hall theorem: the original old done1161 positive
    soundness is an explicit supplied hypothesis, to be discharged by the
    independent checked Hall lane. No candidate enumeration. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Each reachable helper is checked kernel-definitionally, not compared
    against a candidate JS implementation. -/
theorem wideVertexNumeric_eq2039 : WideV24Numeric.vertex = AppendixV.Table.vertex := rfl
theorem wideChargeNumeric_eq2039 : WideV24Numeric.charge705 = RectangularH3.Upper.Ridge.charge705 := rfl
theorem wideCutNumeric_eq2039 : WideV24Numeric.cut = RectangularH3.Upper.Ridge.WideV24.cut := rfl
theorem wideBranchNumeric_eq2039 : WideV24Numeric.branchV = RectangularH3.Upper.Ridge.WideV24.branchV := rfl
theorem wideScanNumeric_eq2039 : WideV24Numeric.scanV = RectangularH3.Upper.Ridge.WideV24.scanV := rfl

/-- Exactly the original numerical and scanV guard of
    literature's autoHallRowsCheck_done1161_b, grouped only for the proof. -/
def HallOriginalGate2039 (a b c j t : Nat) : Prop :=
  (a<256 ∧ 7≤a ∧ a≤b ∧ L a b+5≤c ∧ L a b≤deficit a b c ∧ 2≤j ∧ j+1<a ∧
    2*(j+1)-3+j≤L a b ∧ deficit a b c+(j+2)≤expected a b c ∧
    deficit a b c≤(j+1)*(L a b-(j+1)+1) ∧ t≤j ∧
    deficit a b c≤(t+1)*(L a b-(t+1)+1)) ∧
  RectangularH3.Upper.Ridge.WideV24.scanV (L a b) (deficit a b c) c (expected a b c) j t=true

/-- Actual rank r at cHigh, using the original literal window rather than
    an empirical rank equality. -/
theorem rowDeficit_eq2039 {a b r : Nat} (w : literalFiniteWindow0031 a b r) :
    deficit a b (smallRankHigh0225 a b r)=a*b-r := by
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have er := (direct_rank_top_window0711 ha ab hr rb interval).2
  unfold deficit
  rw [er]

theorem hallGateNumeric_sound2039 (x : RankRow2039) {j t : Nat}
    (w : literalFiniteWindow0031 x.a x.b x.r) (hit : WideV24Numeric.hallGateNumeric2039 x j t=true) :
    HallOriginalGate2039 x.a x.b (smallRankHigh0225 x.a x.b x.r) j t := by
  rcases x with ⟨a,b,r⟩
  have de := rowDeficit_eq2039 w
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have er := (direct_rank_top_window0711 ha ab hr rb interval).2
  unfold WideV24Numeric.hallGateNumeric2039 at hit
  dsimp only at hit
  obtain ⟨numeric,screen⟩ := (Bool.and_eq_true _ _).mp hit
  have hn := of_decide_eq_true numeric
  rw [LNumeric_eq2039,rankHighNumeric_eq2039] at hn
  rw [LNumeric_eq2039,rankHighNumeric_eq2039,wideScanNumeric_eq2039] at screen
  unfold HallOriginalGate2039
  rw [de,er]
  exact ⟨hn,screen⟩

/-- Exact abstract signature supplied by the checked Hall lane. This is a
    hypothesis, not a new proof of old geometry. Positive search produces
    original done1161 membership only through this actual theorem. -/
theorem hallOldCandidate_done1161_of_sound2039
    (rowsCheck : Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ {a b c j t : Nat}, rowsCheck a (b-1) (deficit a b c) j=true →
      HallOriginalGate2039 a b c j t → done1161 a b c)
    (x : RankRow2039) (hit : WideV24Numeric.hallOldCandidate2039 rowsCheck x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold WideV24Numeric.hallOldCandidate2039 at hit
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hit
  obtain ⟨rows,ts⟩ := (Bool.and_eq_true _ _).mp hj
  obtain ⟨t,_,gate⟩ := List.any_eq_true.mp ts
  have de := rowDeficit_eq2039 w
  exact sound (a:=x.a) (b:=x.b) (c:=smallRankHigh0225 x.a x.b x.r) (j:=j) (t:=t)
    (by simpa only [de] using rows) (hallGateNumeric_sound2039 x w gate)

#print axioms wideVertexNumeric_eq2039
#print axioms wideChargeNumeric_eq2039
#print axioms wideCutNumeric_eq2039
#print axioms wideBranchNumeric_eq2039
#print axioms wideScanNumeric_eq2039
#print axioms rowDeficit_eq2039
#print axioms hallGateNumeric_sound2039
#print axioms hallOldCandidate_done1161_of_sound2039
end RectangularH3.DotFiniteNarrow2039
