import FinitePostDPScanVBridge2039
import FinitePostDPDone1161Consumer2039
import FBAutoDone1161

/-! SOURCE-ONLY exact connector to the independent literature lane.
    FBAutoDone1161 and the scanV semantic bridge MUST be actually accepted
    strict/type/K before this source is checked. No assumed Hall theorem,
    unchecked arithmetic, candidate membership, or negative-hit inference. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Generic checker soundness hypothesis discharged by the exact original
    HallRows positive theorem, with every actual numeric/scanV gate. -/
theorem autoHallOriginalGate_sound2039 {a b c j t : Nat}
    (hit : RectangularH3.DotFBWeighted.autoHallRowsCheck a (b-1) (deficit a b c) j=true)
    (gate : HallOriginalGate2039 a b c j t) : done1161 a b c := by
  obtain ⟨⟨abyte,ha,ab,edge,big,hj,ka,len,room,mass,tj,terminal⟩,screen⟩ := gate
  exact RectangularH3.DotFBWeighted.autoHallRowsCheck_done1161_b
    hit abyte ha ab edge big hj ka len room mass tj terminal screen

/-- Executable bounded candidate positive old checker. It never labels a
    row excluded merely because no Hall proposal passes. -/
def autoHallOldCheck2039 (x : RankRow2039) : Bool :=
  WideV24Numeric.hallOldCandidate2039 RectangularH3.DotFBWeighted.autoHallRowsCheck x

theorem autoHallOldCheck_done11612039 (x : RankRow2039)
    (hit : autoHallOldCheck2039 x=true) (w : literalFiniteWindow0031 x.a x.b x.r) :
    done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
  hallOldCandidate_done1161_of_sound2039 RectangularH3.DotFBWeighted.autoHallRowsCheck
    (fun {a b c j t} h g=>autoHallOriginalGate_sound2039 (a:=a) (b:=b) (c:=c) (j:=j) (t:=t) h g) x hit w

theorem autoHallOldCheck_soundFA2039 :
    ∀ x, autoHallOldCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  done1161_oldCheckSoundA2039 autoHallOldCheck2039 autoHallOldCheck_done11612039

theorem autoHallOldCheck_soundFB2039 :
    ∀ x, autoHallOldCheck2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  done1161_oldCheckSoundB2039 autoHallOldCheck2039 autoHallOldCheck_done11612039

#print axioms autoHallOriginalGate_sound2039
#print axioms autoHallOldCheck_done11612039
#print axioms autoHallOldCheck_soundFA2039
#print axioms autoHallOldCheck_soundFB2039
end RectangularH3.DotFiniteNarrow2039
