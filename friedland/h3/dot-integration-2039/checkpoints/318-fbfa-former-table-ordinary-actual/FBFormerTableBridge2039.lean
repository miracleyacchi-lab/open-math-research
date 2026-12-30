import FBFormerTableNumeric2039
import FinitePostDPExecutableBridge2039
import FinitePostDPDone1161Consumer2039

/-! SOURCE-ONLY actual positive original Appendix V.4 row exclusion.
    No import of grid316 or six-bank geometry. The original done1161
    predicate already excludes the ordinary table entries. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerVRows_eq2039 : FormerVTableNumeric.rows = AppendixV.Table.rows := rfl
theorem formerVLast3_eq2039 : FormerVTableNumeric.last3 = AppendixV.Table.last3 := rfl

/-- At exact cHigh and its window rank, a positive row lookup yields an
    original done1161 witness, never a new GridSpan proof or a last3 claim. -/
theorem formerVTable_done11612039 (x : RankRow2039)
    (hit : FormerVTableNumeric.hit2039 x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  have er : expected x.a x.b (smallRankHigh0225 x.a x.b x.r)=x.r := by
    obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
    exact (direct_rank_top_window0711 ha ab hr rb interval).2
  unfold FormerVTableNumeric.hit2039 at hit
  obtain ⟨z,mem,hz⟩ := List.any_eq_true.mp hit
  rcases z with ⟨a,b,e,c,r,h⟩
  dsimp only at hz
  obtain ⟨ha,hb,hc,hr,om⟩ := of_decide_eq_true hz
  rw [formerVRows_eq2039] at mem
  rw [formerVLast3_eq2039] at om
  rw [ha,hb,hc,hr,rankHighNumeric_eq2039] at mem om
  -- Rewrite the expected rank in the TARGET only. Rewriting ←er
  -- at mem would also rewrite x.r INSIDE smallRankHigh0225.
  refine .inl (.inr (.inr ⟨e,h,?_,?_⟩))
  · rw [er]
    exact mem
  · rw [er]
    exact om

theorem formerVTable_oldSoundA2039 :
    ∀ x, FormerVTableNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  done1161_oldCheckSoundA2039 FormerVTableNumeric.hit2039 formerVTable_done11612039

theorem formerVTable_oldSoundB2039 :
    ∀ x, FormerVTableNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  done1161_oldCheckSoundB2039 FormerVTableNumeric.hit2039 formerVTable_done11612039

#print axioms formerVRows_eq2039
#print axioms formerVLast3_eq2039
#print axioms formerVTable_done11612039
#print axioms formerVTable_oldSoundA2039
#print axioms formerVTable_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
