import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_15
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_20
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_27
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_36
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
import ResearchVerification.Friedland.SquareH2.OddLiteralExceptions

/-! Exact dispatch for all retained ordinary small-odd anchors. Only three distinct special paper constructions remain explicit premises. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddHeadCoreDispatch

open SquareWidthAnchors SmallOddAnchorDispatch

theorem remaining (h921 : BoundedSquare 9 21) (h970 : BoundedSquare 9 70)
    (h13258 : BoundedSquare 13 258) : SmallOddGridAnchors.RemainingSeeds := by
  refine ⟨?_,?_,?_⟩
  · intro m hm h9 h11 h217
    simp only [widths9,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · subst m
      exact False.elim (h9 rfl)
    · subst m
      exact HeadCoreAnchor9_10.square
    · subst m
      exact False.elim (h11 rfl)
    · subst m
      exact HeadCoreAnchor9_12.square
    · subst m
      exact HeadCoreAnchor9_15.square
    · subst m
      exact HeadCoreAnchor9_18.square
    · subst m
      exact h921
    · subst m
      exact HeadCoreAnchor9_28.square
    · subst m
      exact HeadCoreAnchor9_41.square
    · subst m
      exact h970
    · subst m
      exact False.elim (h217 rfl)
  · intro m hm h11 h12 h16 h441
    simp only [widths11,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · subst m
      exact False.elim (h11 rfl)
    · subst m
      exact False.elim (h12 rfl)
    · subst m
      exact HeadCoreAnchor11_15.square
    · subst m
      exact False.elim (h16 rfl)
    · subst m
      exact HeadCoreAnchor11_17.square
    · subst m
      exact HeadCoreAnchor11_20.square
    · subst m
      exact HeadCoreAnchor11_23.square
    · subst m
      exact HeadCoreAnchor11_26.square
    · subst m
      exact HeadCoreAnchor11_31.square
    · subst m
      exact HeadCoreAnchor11_36.square
    · subst m
      exact HeadCoreAnchor11_45.square
    · subst m
      exact HeadCoreAnchor11_60.square
    · subst m
      exact HeadCoreAnchor11_85.square
    · subst m
      exact HeadCoreAnchor11_144.square
    · subst m
      exact False.elim (h441 rfl)
  · intro m hm h781
    simp only [widths13,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · subst m
      exact HeadCoreAnchor13_13.square
    · subst m
      exact HeadCoreAnchor13_14.square
    · subst m
      exact HeadCoreAnchor13_15.square
    · subst m
      exact HeadCoreAnchor13_16.square
    · subst m
      exact HeadCoreAnchor13_17.square
    · subst m
      exact HeadCoreAnchor13_18.square
    · subst m
      exact HeadCoreAnchor13_19.square
    · subst m
      exact HeadCoreAnchor13_20.square
    · subst m
      exact HeadCoreAnchor13_23.square
    · subst m
      exact HeadCoreAnchor13_24.square
    · subst m
      exact HeadCoreAnchor13_27.square
    · subst m
      exact HeadCoreAnchor13_30.square
    · subst m
      exact HeadCoreAnchor13_33.square
    · subst m
      exact HeadCoreAnchor13_36.square
    · subst m
      exact HeadCoreAnchor13_41.square
    · subst m
      exact HeadCoreAnchor13_48.square
    · subst m
      exact HeadCoreAnchor13_55.square
    · subst m
      exact HeadCoreAnchor13_66.square
    · subst m
      exact HeadCoreAnchor13_83.square
    · subst m
      exact HeadCoreAnchor13_108.square
    · subst m
      exact HeadCoreAnchor13_153.square
    · subst m
      exact h13258
    · subst m
      exact False.elim (h781 rfl)

theorem exact_of_last_three (h921 : BoundedSquare 9 21)
    (h970 : BoundedSquare 9 70) (h13258 : BoundedSquare 13 258) :
    H2AnchorEquivalence.H2Exact :=
  OddLiteralExceptions.exact_of_small_remaining (remaining h921 h970 h13258)

#print axioms exact_of_last_three

end ResearchVerification.Friedland.SquareH2.SmallOddHeadCoreDispatch
