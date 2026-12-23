import BalancedAdaptivePhysical2258
import BandLowerGridComplete0027
import BelowQPhysical2159
import BelowQRank2159
import BelowThree15ValidSplit0225
import BelowTwoPhysical2253
import BelowTwoRank2253
import Centered32PureQuotaGrid1858
import Centered34PureQuotaGrid1858
import CenteredPaired157ActualNative1818
import CyclicAllLocalOrdinary0134
import CyclicAllPackage0134
import CyclicDonorTailRead0005
import CyclicLiteralReceiver00134
import CyclicLiteralReceiver100134
import CyclicLiteralReceiver10134
import CyclicLiteralReceiver110134
import CyclicLiteralReceiver120134
import CyclicLiteralReceiver130134
import CyclicLiteralReceiver140134
import CyclicLiteralReceiver150134
import CyclicLiteralReceiver160134
import CyclicLiteralReceiver170134
import CyclicLiteralReceiver180134
import CyclicLiteralReceiver190134
import CyclicLiteralReceiver200134
import CyclicLiteralReceiver20134
import CyclicLiteralReceiver210134
import CyclicLiteralReceiver220134
import CyclicLiteralReceiver230134
import CyclicLiteralReceiver240134
import CyclicLiteralReceiver30134
import CyclicLiteralReceiver40134
import CyclicLiteralReceiver50134
import CyclicLiteralReceiver60134
import CyclicLiteralReceiver70134
import CyclicLiteralReceiver80134
import CyclicLiteralReceiver90134
import CyclicLocalPivot0005
import CyclicRosterFromLocal0027
import CyclicShiftNativeGate0338
import D2Binary61143Data0005Part5v0027
import D2Grid4x5x82342
import D8Plateau2232
import EarlyActiveGate0338
import EarlyEvenSmallRank0058
import EarlyGroupedGate0411
import Even4ShortActive2253
import EvenPureQuotaPhysical1858
import EvenShortSmall0058
import EvenTwoValid0143
import FirstAxis10BelowSplit2113
import FirstAxis10BelowSplitRank2113
import FirstAxis447Grid1858
import FirstAxis469Grid2033
import FirstAxis556Grid2113
import FirstAxis557Grid2333
import FirstAxis7914XorValid0258
import FirstAxis7EvenShortRank2033
import FirstAxis7EvenShortShift2033
import FirstAxis9BelowSplit2113
import FirstAxis9BelowSplitRank2113
import Five1014Valid0812
import Five1216Valid0853
import Five812Valid0853
import FiveBottomEvenValid0411
import FiveBottomOddValid0411
import FiveGapTwoEvenValid0615
import FiveGapTwoOddValid0534
import FourS1Valid0933
import G29OneTargetCompletedSpan
import G9OddFullRosterGrid0615
import GF5ShardF42566ActualVQR0134
import GF5ShardF42566OwnNullReadback0v0134
import GF5ShardF42566OwnNullReadback10v0134Part2v0005
import GF5ShardF42566OwnNullReadback1v0134
import GF5ShardF42566OwnNullReadback2v0134
import GF5ShardF42566OwnNullReadback3v0134
import GF5ShardF42566OwnNullReadback4v0134
import GF5ShardF42566OwnNullReadback5v0134
import GF5ShardF42566OwnNullReadback6v0134
import GF5ShardF42566OwnNullReadback7v0134
import GF5ShardF42566OwnNullReadback8v0134
import GF5ShardF42566OwnNullReadback9v0134Part2v0005
import GF5ShardF42566VG
import GF5ShardF42566VOwn
import GF5ShardF42566VQREarly0113
import GF5ShardF42772Grid
import GeneralEvenShortShift2033
import GeneralEvenT2FullShift2113
import HigherActualAnchoredFibre1159Relink1300
import HigherActualInitialCoreLabels1226Relink1328
import HigherActualJoinedQuotientOnto1552Thin1419
import HigherActualMarkedSpareScalarJoin1600Thin1419
import HigherActualMarkedTensorRoster1600Thin1352
import HigherActualOriginalSlots1759Light1828Relink1328
import HigherActualOwnerNormalization1703Thin1352
import HigherActualRawFrameDimGS1732
import HigherActualSlotLoadEval1552Thin1419
import HigherActualWideSqrtInputs1828
import HigherPrivateCoreFixedProjection1104
import HigherStaticGridOfRawOpen1759Split1352
import LowerOddValid0225
import Odd4ShortActive2253
import Odd5ShortRank2253
import Odd5ShortShift2253
import Odd5_4_11_25Grid
import Odd6ShortRank2159
import Odd6ShortShift2159
import Odd7ShortRank2113
import Odd7ShortShift2113
import OddFourBlockGrid2159
import OddFourBlockRank2159
import OddSevenT4Active2253
import OddShortTailPhysical2159
import OddShortTailRank2159
import OddT2Actual67132253
import OfficialAfterA17FifthD9AndD71104
import PencilMatchingGate2342
import PencilOddGate2320
import PureNumericRoster1858
import Seven7717Valid0711
import SharedSpineActualPhysicalQLiteralRaw
import SharedSpineActualScalarRosterCard
import SharedSpineCase3aGridFromNativePoint
import SharedSpineFirstBatchChangedEntire
import SharedSpineFirstScalarCoreRosterShear
import SharedSpineHalfKLabelRoster
import SharedSpineNormalAffineGenuineSchubertSeparatedRelink1159
import SharedSpineScalarOldGraphCoordinates
import SharedSpineScalarPhysicalFactoredRoster
import SharedSpineScalarRawProductRoster
import SharedSpineScalarRealizesAllGraphs
import SharedSpineShiftBlockFirstRestricted
import SmallDeficitSaturation0258
import ThirdG9EvenWideValidP371300
import ThirdG9MixedValid1702
import ThirdWingThinA17Part05
import ThirdWingThinA17Part06
import ThirdWingThinA17Part07

open Lean Elab Command
set_option Elab.async false

def x2Replay1015 (path : String) (selected : List String) : CommandElabM Unit := do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨path⟩
  for name in selected do
    let some c := d.constants.find? (fun t => t.name.toString == name)
      | throwError "original declaration absent: {name}"
    if (← getEnv).contains c.name then
      throwError "unexpected previously imported declaration: {name}"
    match c with
    | .inductInfo info =>
      unless info.all == [info.name] && info.numNested == 0 && !info.isUnsafe do
        throwError "unsupported inductive form: {name}"
      let ctors ← info.ctors.mapM (fun n => do
        let some (.ctorInfo v) := d.constants.find? (·.name == n)
          | throwError "original constructor absent: {n}"
        pure ({name := v.name, type := v.type} : Constructor))
      liftCoreM <| Lean.addDecl (.inductDecl info.levelParams info.numParams [{name := info.name, type := info.type, ctors := ctors}] false)
      let some (.inductInfo k) := (← getEnv).find? info.name
        | throwError "kernel failed to register inductive: {name}"
      unless info.name == k.name && info.levelParams == k.levelParams && info.type == k.type && info.numParams == k.numParams && info.numIndices == k.numIndices && info.all == k.all && info.ctors == k.ctors && info.numNested == k.numNested && info.isRec == k.isRec && info.isUnsafe == k.isUnsafe && info.isReflexive == k.isReflexive do
        throwError "different checked inductive metadata: {name}"
      for n in info.ctors do
        let some (.ctorInfo orig) := d.constants.find? (·.name == n)
          | throwError "missing original constructor"
        let some (.ctorInfo checked) := (← getEnv).find? n
          | throwError "missing checked constructor"
        unless orig == checked do throwError "different constructor metadata: {n}"
      for v in d.constants do
        match v with
        | .recInfo orig =>
          if orig.all.contains info.name then
            let some (.recInfo checked) := (← getEnv).find? orig.name
              | throwError "missing checked recursor: {orig.name}"
            unless orig == checked do throwError "different recursor metadata: {orig.name}"
        | _ => pure ()
    | _ =>
      let env ← getEnv
      unless c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) do
        throwError "missing exact dependency: {name}: {c.getUsedConstantsAsSet.toList.filter (fun n => !env.contains n)}"
      let dec : Declaration ← match c with
        | .thmInfo info => pure (.thmDecl info)
        | .defnInfo info =>
          if info.safety == .safe then pure (.defnDecl info)
          else throwError "non-safe definition: {name}"
        | .opaqueInfo info =>
          if !info.isUnsafe then pure (.opaqueDecl info)
          else throwError "non-safe opaque: {name}"
        | _ => throwError "unsupported declaration; no axioms: {name}"
      liftCoreM <| Lean.addDecl dec
      let some checked := (← getEnv).find? c.name
        | throwError "kernel did not register declaration: {name}"
      unless checked.type == c.type && checked.levelParams == c.levelParams &&
          checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
        throwError "kernel declaration differs: {name}"
      match c, checked with
      | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
      | .defnInfo v, .defnInfo w =>
        unless v.hints == w.hints && v.safety == w.safety do
          throwError "kernel reducibility/safety differs: {name}"
      | _, _ => throwError "kernel kind differs: {name}"
  let _ := reg
