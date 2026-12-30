import FinitePostDPEnumeration2039

/-! SOURCE-ONLY tiny literal old done1161 positive consumer for Hall/Plan
    witnesses in either current post-DP leaf. Actual old proof remains with
    literature lane. No change of original predicate and no false nonhit. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem postFA_done1161_excludes2039 {x : RankRow2039}
    (hit : done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  have pre : box1160 done1161 pendingFA x.a x.b x.r := guard.1.1.1
  exact pre.2 hit

theorem postFB_done1161_excludes2039 {x : RankRow2039}
    (hit : done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro guard
  have pre : box1160 done1161 pendingFB x.a x.b x.r := guard.1.1.1
  exact pre.2 hit

/-- Old positive checker may use the exact finite window in its proof.
    If its sufficient check is false, the row remains open to other branches. -/
theorem done1161_oldCheckSoundA2039 (check : RankRow2039 → Bool)
    (sound : ∀ x, check x=true → literalFiniteWindow0031 x.a x.b x.r →
      done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ∀ x, check x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x hit guard
  exact postFA_done1161_excludes2039 (sound x hit guard.2.1) guard

theorem done1161_oldCheckSoundB2039 (check : RankRow2039 → Bool)
    (sound : ∀ x, check x=true → literalFiniteWindow0031 x.a x.b x.r →
      done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ∀ x, check x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x hit guard
  exact postFB_done1161_excludes2039 (sound x hit guard.2.1) guard

#print axioms postFA_done1161_excludes2039
#print axioms postFB_done1161_excludes2039
#print axioms done1161_oldCheckSoundA2039
#print axioms done1161_oldCheckSoundB2039
end RectangularH3.DotFiniteNarrow2039
