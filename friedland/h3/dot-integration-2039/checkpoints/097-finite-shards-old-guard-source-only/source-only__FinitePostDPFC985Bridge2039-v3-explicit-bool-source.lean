import FinitePostDPExecutableBridge2039
import FinitePostDPFC985Numeric2039
import FinitePostDPOldBranch2039

/-! SOURCE-ONLY exact local original paid985 arithmetical exclusion. This
    uses no FC geometry import: literal old guard and exact positive checker
    equality suffice. No FC residual claim, no global list evaluation. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Every imported helper is definitionally compared against the exact
    selected original checked source before using the pure computation. -/
theorem fc985V_eq2039 : FC985Numeric.V = FCCheck.V := rfl
theorem fc985P_eq2039 : FC985Numeric.P = FCCheck.P := rfl
theorem fc985U_eq2039 : FC985Numeric.U = FCCheck.U := rfl
theorem fc985H_eq2039 : FC985Numeric.H = FCCheck.H := rfl
theorem fc985After_eq2039 : FC985Numeric.after = FCCheck.after := rfl
theorem fc985Feas_eq2039 : FC985Numeric.feas = FCCheck.feas := rfl
theorem fc985Fan_eq2039 : FC985Numeric.fan = FCCheck.fan := rfl
theorem fc985Bill_eq2039 : FC985Numeric.bill = FCCheck.bill := rfl

/-- The actual literal window identifies the rank at its high endpoint.
    This transports E=ab-r, not a rounded or independently guessed r. -/
theorem fc985Numeric_hit_sound2039 (x : RankRow2039)
    (w : literalFiniteWindow0031 x.a x.b x.r) (hit : FC985Numeric.hit2039 x=true) :
    RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  rcases x with ⟨a,b,r⟩
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have rank : expected a b (smallRankHigh0225 a b r)=r :=
    (direct_rank_top_window0711 ha ab hr rb interval).2
  have eq : deficit a b (smallRankHigh0225 a b r)=a*b-r := by
    unfold deficit
    rw [rank]
  unfold FC985Numeric.hit2039 at hit
  dsimp only at hit
  obtain ⟨numeric,search⟩ := (Bool.and_eq_true _ _).mp hit
  obtain ⟨a7,edge,big⟩ := of_decide_eq_true numeric
  rw [LNumeric_eq2039,rankHighNumeric_eq2039] at edge
  rw [LNumeric_eq2039] at big
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp search
  obtain ⟨bill,fit⟩ := (Bool.and_eq_true _ _).mp hj
  rw [fc985Bill_eq2039] at bill
  rw [fc985Feas_eq2039,fc985Fan_eq2039] at fit
  have fit' := (Bool.or_eq_true _ _).mp fit
  left
  refine ⟨a7,edge,?_,j,a*b-r,a*b-r,?_,?_,bill,fit'⟩
  · simpa only [eq] using big
  · simpa only [eq] using (le_rfl : a*b-r≤a*b-r)
  · simpa only [eq] using (le_rfl : a*b-r≤a*b-r)

theorem fc985Numeric_oldSoundA2039 (x : RankRow2039) (h : FC985Numeric.hit2039 x=true) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  exact postFA_paid985_excludes2039 (fc985Numeric_hit_sound2039 x guard.2.1 h) guard

theorem fc985Numeric_oldSoundB2039 (x : RankRow2039) (h : FC985Numeric.hit2039 x=true) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro guard
  exact postFB_paid985_excludes2039 (fc985Numeric_hit_sound2039 x guard.2.1 h) guard

#print axioms fc985V_eq2039
#print axioms fc985P_eq2039
#print axioms fc985U_eq2039
#print axioms fc985H_eq2039
#print axioms fc985After_eq2039
#print axioms fc985Feas_eq2039
#print axioms fc985Fan_eq2039
#print axioms fc985Bill_eq2039
#print axioms fc985Numeric_hit_sound2039
#print axioms fc985Numeric_oldSoundA2039
#print axioms fc985Numeric_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
