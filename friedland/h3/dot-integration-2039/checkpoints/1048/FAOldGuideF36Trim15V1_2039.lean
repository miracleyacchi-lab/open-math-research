import FA1313CurrentFPartialTrimFinal36_2039
import FAOldGuideWidthTrimV1_2039
import FAOldGuideW13_39V1_2039
import FAOldGuideBatchAV1_2039
import FAOldGuideBatchBV2_2039
import FAOldGuideBatchCV2_2039
import FAOldGuideBatchDV2_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039

noncomputable def faOldGuideF36WidthRecords15_2039 :
    List (WidthBoxProof2039 PostDPFA2039) :=
  [FAOldGuideW13_392039.widthRecord2039,
   FAOldGuideW14_432039.widthRecord2039,
   FAOldGuideW15_452039.widthRecord2039,
   FAOldGuideW17_542039.widthRecord2039,
   FAOldGuideW18_532039.widthRecord2039,
   FAOldGuideW18_572039.widthRecord2039,
   FAOldGuideW18_582039.widthRecord2039,
   FAOldGuideW18_592039.widthRecord2039,
   FAOldGuideW18_602039.widthRecord2039,
   FAOldGuideW19_552039.widthRecord2039,
   FAOldGuideW20_592039.widthRecord2039,
   FAOldGuideW20_612039.widthRecord2039,
   FAOldGuideW20_632039.widthRecord2039,
   FAOldGuideW21_612039.widthRecord2039,
   FAOldGuideW24_492039.widthRecord2039]

theorem f36OldGuide15_toPostFA2039 {a b r : Nat}
    (h : PostDPFAMinus13211322And1313Partial36_2039 a b r) :
    PostDPFA2039 a b r := h.1.1.1

def PostDPFAMinusF36OldGuide15_2039 : Scope :=
  faOldGuideWidthRemainder2039 PostDPFAMinus13211322And1313Partial36_2039
    faOldGuideF36WidthRecords15_2039

theorem finite1275_F36_FB154_oldGuide15_trim2039 :
    finite1275 ↔ Box193 PostDPFAMinusF36OldGuide15_2039 ∧
      Box193 PostDPFBMinusRows1241251542039 :=
  finite1275_postDP_rows124125154_width13211322_1313rows36_trim2039.trans
    (and_congr (faOldGuideWidthTrim2039 f36OldGuide15_toPostFA2039
      faOldGuideF36WidthRecords15_2039) Iff.rfl)

#print axioms faOldGuideF36WidthRecords15_2039
#print axioms f36OldGuide15_toPostFA2039
#print axioms finite1275_F36_FB154_oldGuide15_trim2039
end RectangularH3.DotFiniteNarrow2039
