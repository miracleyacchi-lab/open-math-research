import FA1313OldGuide15Trim9597_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example : finite1275 ↔ Box193 PostDPFAMinusF36OldGuide15And9597_2039 ∧
    Box193 PostDPFBMinusRows1241251542039 :=
  finite1275_F38_FB154_oldGuide15_trim2039

example (a b r : Nat) :
    PostDPFAMinusF36OldGuide15And9597_2039 a b r ↔
      (PostDPFAMinus13211322And1313Partial36_2039 a b r ∧
        faOldGuideWidthHit2039 faOldGuideF36WidthRecords15_2039 a b = false) ∧
      ¬(a = 13 ∧ b = 13 ∧ r ∈ ([95,97] : List Nat)) := Iff.rfl

example : Box193 PostDPFAMinusF36OldGuide15_2039 ↔
    Box193 PostDPFAMinusF36OldGuide15And9597_2039 :=
  box193_oldGuide15Trim9597_2039

example (r : Nat) (h : r ∈ ([95,97] : List Nat)) :
    ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ :=
  oldGuide15_actual9597_guardedCover2039 r h

example {a b r : Nat} :
    PostDPFAMinusF36OldGuide15And9597_2039 a b r → PostDPFA2039 a b r :=
  f38OldGuide15_toPostFA2039

#check @finite1275_F38_FB154_oldGuide15_trim2039
#check @f38OldGuide15_toPostFA2039
#print axioms f36OldGuide15_latest_toPostFA2039
#print axioms oldGuide15_actual9597_guardedCover2039
#print axioms box193_oldGuide15Trim9597_2039
#print axioms finite1275_F38_FB154_oldGuide15_trim2039
#print axioms f38OldGuide15_toPostFA2039
