import FAOldGuideBy89V1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FAOldGuideW13_412039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def guideRows2039 : Array (Option FAOldGuideExt2039) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,some (.old (.twoLite)),none,none,some (.old (.twoLite)),
  none,some (.old (.twoLite)),none,some (.old (.hard)),none,some (.old (.twoLite)),none,some (.old (.twoLite)),
  none,some (.old (.twoLite)),none,none,none,none,some (.old (.twoLite)),none,
  some (.old (.hard)),none,none,none,none,some (.old (.twoLite)),none,some (.old (.twoLite)),
  none,none,none,none,none,some (.old (.hard)),none,none,
  none,none,none,none,none,none,none,none,
  none,none,some (.old (.hard)),none,none,some (.old (.hard)),none,some (.old (.bank 5 4)),
  none,none,some (.old (.bank 5 4)),some (.old (.bank 5 4)),none,some (.old (.bank 5 4)),some (.old (.bank 5 3)),some (.old (.bank 5 3)),
  none,some (.by89 5),some (.old (.fc985 5 169 192)),some (.old (.fc985 5 169 191)),none,some (.old (.fc985 5 169 189)),some (.old (.fc985 5 169 188)),some (.old (.fc985 5 169 187)),
  some (.old (.fc985 5 169 186)),none,some (.old (.fc985 5 169 184)),some (.old (.fc985 5 169 183)),some (.old (.fc985 5 169 182)),some (.old (.fc985 5 169 181)),none,some (.old (.fc985 5 169 179)),
  some (.old (.fc985 5 169 178)),some (.old (.fc985 5 169 177)),some (.old (.fc985 5 169 176)),some (.old (.fc985 5 169 175)),some (.old (.fc985 5 169 174)),some (.old (.fc985 5 169 173)),some (.old (.fc985 5 169 172)),some (.old (.fc985 5 169 171)),
  some (.old (.fc985 5 169 170)),some (.old (.fc985 5 169 169)),none,some (.old (.bank 4 3)),some (.old (.bank 4 3)),some (.old (.ridge 4)),some (.old (.ridge 4)),some (.old (.ridge 4)),
  some (.old (.ridge 4)),some (.old (.ridge 4)),some (.old (.ridge 4)),some (.old (.ridge 4)),some (.old (.fc985 5 133 158)),some (.old (.fc985 5 133 157)),some (.old (.fc985 5 133 156)),some (.old (.fc985 5 133 155)),
  some (.old (.fc985 5 133 154)),some (.old (.fc985 4 119 153)),some (.old (.fc985 4 119 152)),some (.old (.fc985 4 119 151)),some (.old (.fc985 4 119 150)),some (.old (.fc985 4 119 149)),some (.old (.fc985 4 119 148)),none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none]

def guide2039 : FAOldGuideExtLookup2039 := fun x =>
  if x.a=13 ∧ x.b=41 ∧ 267≤x.r then
    (guideRows2039[x.r-267]?).getD none
  else none

def dp2039 : ExecutableDPWitness2039 := fun x =>
  if x.a=13 ∧ x.b=41 then
    match x.r with
    | 295 => some (2,0)
    | 301 => some (4,87112285936830849048127112918946900082696)
    | 303 => some (3,1303144817186325848018459153139720)
    | 308 => some (2,7983156419997751268769904189243398150)
    | 310 => some (3,43582732732670971563232402291581547186176)
    | 314 => some (2,174245839511455530246915357338914107981848)
    | 315 => some (3,130710984977906585529977254320462219984896)
    | 317 => some (2,10912972229987876386712238032740268652550)
    | 319 => some (2,76223250190290217931416600793595659710464)
    | 320 => some (2,163396706575143813067396218076956626792448)
    | 322 => some (2,18633855351066863169082199908745779200)
    | 324 => some (3,76276440106570962890743860142084357881856)
    | 327 => some (2,217820591669277261967373414888230533242910)
    | 331 => some (2,103546928385459406422999937214388258209806)
    | _ => none
  else none

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideExtHit2039 guide2039)
      faOldGuideNoPaid2039 dp2039 13 41 267 409=true := by decide +kernel

noncomputable def bandProof2039 : RankBandProof2039 PostDPFA2039 13 41 :=
  faOldGuideExtBand2039 guide2039 dp2039 13 41 267 409 bandCheck_true2039

theorem width2039 : Box193 (AtWidth2039 PostDPFA2039 13 41) :=
  box193A_of_rankBandMetadata2039 13 41 [bandProof2039] (by decide +kernel)

noncomputable def widthRecord2039 : WidthBoxProof2039 PostDPFA2039 :=
  ⟨13,41,width2039⟩

#print axioms bandCheck_true2039
#print axioms bandProof2039
#print axioms width2039
#print axioms widthRecord2039
end RectangularH3.DotFiniteNarrow2039.FAOldGuideW13_412039
