import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_35
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_26
import ResearchVerification.Friedland.SquareH2.OddAnalyticClosure

/-! Exact eleven retained odd exception formats, using their original
fixed factors and proof certificates. No extra premise for these
finite cases remains in the source endpoint. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralExceptions

open SquareWidthAnchors

theorem all_exceptions : OddFiniteIntegration.LiteralExceptions := by
  intro a m h
  simp only [OddFiniteIntegration.exceptions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded15_15.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded15_17.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded15_26.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded17_18.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded17_35.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded19_23.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded21_23.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded21_26.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded23_23.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded23_24.square
  · have ha := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    subst a
    subst m
    exact OddLiteralSeeded23_26.square

theorem exact_of_small_remaining (hs : SmallOddGridAnchors.RemainingSeeds) :
    H2AnchorEquivalence.H2Exact :=
  OddAnalyticClosure.exact_of_finite_remaining hs all_exceptions

#print axioms all_exceptions
#print axioms exact_of_small_remaining

end ResearchVerification.Friedland.SquareH2.OddLiteralExceptions
