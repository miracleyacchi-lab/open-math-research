import FinitePostDPExecutableBridge2039
import FinitePostDPFC985SuppliedNumeric2039

/-! SOURCE ONLY, narrowly restricted to original paid985 left disjunct and
    the current FA leaf. Pure arithmetic copied unchanged from Four's exact
    source; no canonical-x=y search acceptance, no FC geometry, no count.
    Original helper equality is mandatory before the supplied proof is used. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem fc985V_eq2039 : FC985Numeric.V = FCCheck.V := rfl
theorem fc985P_eq2039 : FC985Numeric.P = FCCheck.P := rfl
theorem fc985U_eq2039 : FC985Numeric.U = FCCheck.U := rfl
theorem fc985H_eq2039 : FC985Numeric.H = FCCheck.H := rfl
theorem fc985After_eq2039 : FC985Numeric.after = FCCheck.after := rfl
theorem fc985Feas_eq2039 : FC985Numeric.feas = FCCheck.feas := rfl
theorem fc985Fan_eq2039 : FC985Numeric.fan = FCCheck.fan := rfl
theorem fc985Bill_eq2039 : FC985Numeric.bill = FCCheck.bill := rfl

/-- The exact current FA preleaf includes original `beyond`; it rejects the
    original paid985, not a reconstructed interval or candidate predicate. -/
theorem postFA_paid985_excludes2039 {x : RankRow2039}
    (hit : RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  have base : beyond Unified109.finiteA x.a x.b x.r := guard.1.1.1.1.1
  exact base.1.2 hit

/-- Exactly the original interval witness, transported at the literal
    high endpoint. Adapted from Four's supplied bridge; no new search. -/
theorem fc985Supplied_hit_sound2039 (x : RankRow2039)
    (w : literalFiniteWindow0031 x.a x.b x.r) (q : FC985Numeric.Supplied985Witness2039)
    (hit : FC985Numeric.suppliedHit2039 x q=true) :
    RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  rcases x with ⟨a,b,r⟩
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have rank : expected a b (smallRankHigh0225 a b r)=r :=
    (direct_rank_top_window0711 ha ab hr rb interval).2
  have eq : deficit a b (smallRankHigh0225 a b r)=a*b-r := by
    unfold deficit
    rw [rank]
  unfold FC985Numeric.suppliedHit2039 at hit
  dsimp only at hit
  obtain ⟨numeric,checks⟩ := (Bool.and_eq_true _ _).mp hit
  obtain ⟨a7,edge,big,lo,hi⟩ := of_decide_eq_true numeric
  rw [LNumeric_eq2039,rankHighNumeric_eq2039] at edge
  rw [LNumeric_eq2039] at big
  obtain ⟨bill,fit⟩ := (Bool.and_eq_true _ _).mp checks
  rw [fc985Bill_eq2039] at bill
  rw [fc985Feas_eq2039,fc985Fan_eq2039] at fit
  have fit' := (Bool.or_eq_true _ _).mp fit
  left
  refine ⟨a7,edge,?_,q.j,q.lo,q.hi,?_,?_,bill,fit'⟩
  · simpa only [eq] using big
  · simpa only [eq] using lo
  · simpa only [eq] using hi

theorem fc985Supplied_oldSoundA2039 (x : RankRow2039)
    (q : FC985Numeric.Supplied985Witness2039) (h : FC985Numeric.suppliedHit2039 x q=true) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  exact postFA_paid985_excludes2039 (fc985Supplied_hit_sound2039 x guard.2.1 q h) guard

#print axioms fc985V_eq2039
#print axioms fc985P_eq2039
#print axioms fc985U_eq2039
#print axioms fc985H_eq2039
#print axioms fc985After_eq2039
#print axioms fc985Feas_eq2039
#print axioms fc985Fan_eq2039
#print axioms fc985Bill_eq2039
#print axioms postFA_paid985_excludes2039
#print axioms fc985Supplied_hit_sound2039
#print axioms fc985Supplied_oldSoundA2039
end RectangularH3.DotFiniteNarrow2039
