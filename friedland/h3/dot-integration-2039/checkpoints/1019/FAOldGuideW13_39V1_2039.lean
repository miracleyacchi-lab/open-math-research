import FAOldGuideV1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FAOldGuideW13_392039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def guideRows2039 : Array (Option FAOldGuide2039) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,some (.twoLite),none,some (.twoLite),none,
  none,some (.twoLite),none,some (.hard),none,some (.twoLite),none,some (.twoLite),
  none,some (.twoLite),none,some (.twoLite),none,some (.twoLite),none,some (.twoLite),
  none,some (.twoLite),none,some (.twoLite),none,none,none,none,
  some (.twoLite),none,none,none,some (.twoLite),none,none,none,
  none,none,none,none,none,none,some (.flow),none,
  none,none,some (.hard),none,some (.bank 5 4),none,none,some (.bank 5 4),
  some (.bank 5 4),none,some (.bank 5 3),some (.bank 5 3),some (.bank 5 3),none,some (.fc985 5 163 183),some (.fc985 5 163 182),
  some (.fc985 5 163 181),none,some (.fc985 5 163 179),some (.fc985 5 163 178),some (.fc985 5 163 177),some (.fc985 5 163 176),none,some (.fc985 5 163 174),
  some (.fc985 5 163 173),some (.fc985 5 163 172),some (.fc985 5 163 171),some (.fc985 5 163 170),some (.fc985 5 163 169),none,some (.fc985 5 163 167),some (.fc985 5 163 166),
  some (.fc985 5 163 165),some (.fc985 5 163 164),some (.fc985 5 163 163),some (.bank 4 3),some (.bank 4 3),some (.bank 4 3),some (.bank 4 3),some (.ridge 4),
  some (.ridge 4),some (.ridge 4),some (.ridge 4),some (.ridge 4),some (.ridge 4),some (.ridge 4),some (.ridge 4),some (.fc985 5 129 150),
  some (.fc985 5 129 149),some (.fc985 5 129 148),some (.fc985 5 129 147),some (.fc985 4 113 146),some (.fc985 4 113 145),some (.fc985 4 113 144),some (.fc985 4 113 143),some (.fc985 4 113 142),
  some (.fc985 4 113 141),none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

def guide2039 : FAOldGuideLookup2039 := fun x =>
  if x.a=13 ∧ x.b=39 ∧ 254≤x.r then
    (guideRows2039[x.r-254]?).getD none
  else none

def dp2039 : ExecutableDPWitness2039 := fun x =>
  if x.a=13 ∧ x.b=39 then
    match x.r with
    | 291 => some (2,15953332097848258331453865334595923970)
    | 293 => some (2,59889696578085171231827329194968018343936)
    | 296 => some (2,10923629419290019423094694213839929528320)
    | 300 => some (2,54445178707350463941602718569894021971977)
    | 301 => some (4,174269778612607140971787486871161338331152)
    | 303 => some (2,163412658611071398471998885229135692562432)
    | 305 => some (2,38164827964907941929695343796729912754182)
    | 306 => some (2,223291712272963885871315780979777595318292)
    | 309 => some (2,103525655544585022322328514146753459603470)
    | 311 => some (4,98075776622921032987312175823112221229056)
    | 315 => some (2,294128959192120859437116471889461937963035)
    | _ => none
  else none

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideHit2039 guide2039)
      faOldGuideNoPaid2039 dp2039 13 39 254 389=true := by decide +kernel

noncomputable def bandProof2039 : RankBandProof2039 PostDPFA2039 13 39 :=
  faOldGuideBand2039 guide2039 dp2039 13 39 254 389 bandCheck_true2039

theorem width2039 : Box193 (AtWidth2039 PostDPFA2039 13 39) :=
  box193A_of_rankBandMetadata2039 13 39 [bandProof2039] (by decide +kernel)

noncomputable def widthRecord2039 : WidthBoxProof2039 PostDPFA2039 :=
  ⟨13,39,width2039⟩

#print axioms bandCheck_true2039
#print axioms bandProof2039
#print axioms width2039
#print axioms widthRecord2039
end RectangularH3.DotFiniteNarrow2039.FAOldGuideW13_392039
