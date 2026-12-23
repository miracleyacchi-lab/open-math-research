module
public import ModularArithmeticBase1059
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayScope1059 (path : String) (selected : List String) : CommandElabM Unit := do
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
      liftCoreM <| Lean.addDecl dec (forceExpose := match c with | .defnInfo _ => true | _ => false)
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

run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["RectangularH3.Backwards107.afterHit"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.deficit"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortValid1015.olean" ["RectangularH3.Backwards107.generalFirstExcessShortHit1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralS1Valid1015.olean" ["RectangularH3.Backwards107.generalFirstExcessHit1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1ShortValid1015.olean" ["RectangularH3.Backwards107.fourFirstExcessShortHit1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveS1Valid1015.olean" ["RectangularH3.Backwards107.fiveFirstExcessHit1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Valid0933.olean" ["RectangularH3.Backwards107.fourFirstExcessHit0933"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five812Valid0853.olean" ["RectangularH3.Backwards107.five812Hit0853"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five1216Valid0853.olean" ["RectangularH3.Backwards107.five1216Hit0853"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five1014Valid0812.olean" ["RectangularH3.Backwards107.five1014Hit0812"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveGapTwoEvenValid0615.olean" ["RectangularH3.Backwards107.fiveGapTwoEvenHit0615"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveGapTwoOddValid0534.olean" ["RectangularH3.Backwards107.fiveGapTwoOddHit0534"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveBottomEvenValid0411.olean" ["RectangularH3.Backwards107.fiveBottomEvenHit0411"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveBottomOddValid0411.olean" ["RectangularH3.Backwards107.fiveBottomOddHit0411"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EarlyGroupedGate0411.olean" ["RectangularH3.Backwards107.groupedQuota0411", "RectangularH3.Backwards107.GroupedBudget0411", "RectangularH3.Backwards107.ActiveGroupedGate0411", "RectangularH3.Backwards107.activeGroupedHit0411"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EarlyActiveGate0338.olean" ["RectangularH3.Backwards107.activeWidth0338", "RectangularH3.Backwards107.ActivePermutationGate0338", "RectangularH3.Backwards107.activePermutationHit0338"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/CyclicShiftNativeGate0338.olean" ["RectangularH3.EarlyTransport46.cyclicWidth0338"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdCyclicShiftPlan102.olean" ["RectangularH3.EarlyTransport46.thirdRotate102"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/CyclicShiftNativeGate0338.olean" ["RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338", "RectangularH3.Backwards107.cyclicShiftNativeHit0338"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis7914XorValid0258.olean" ["RectangularH3.Backwards107.noncyclic7914Hit0258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/LowerOddValid0225.olean" ["RectangularH3.Backwards107.lowerOddBoundaryHit0225"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenTwoValid0143.olean" ["RectangularH3.Backwards107.evenOwnerTwoAltHit0143"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenSmallShortCut0058.olean" ["RectangularH3.Backwards107.evenSmallShortHit0058"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis557Cut0058.olean" ["RectangularH3.Backwards107.firstAxis557Hit0058"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddSevenT4AfterOddT2ResidualCut2333.olean" ["RectangularH3.Backwards107.oddSevenT4Hit2333"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddT2Actual6713AfterBelowThreeCut2333.olean" ["RectangularH3.Backwards107.oddT2Residual6713Hit2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/BelowThree15ValidSplit0225.olean" ["RectangularH3.Backwards107.belowThree15Hit2333"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd5AfterBelowTwoCut2253.olean" ["RectangularH3.Backwards107.odd5ShortShiftHit2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/BelowTwoCut2253.olean" ["RectangularH3.Backwards107.belowTwoSymbolicHit2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourShortCut2253.olean" ["RectangularH3.Backwards107.fourShortShiftHit2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddFourShortShiftCut2159.olean" ["RectangularH3.Backwards107.oddFourShortShiftHit2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterOddShortTail2159.olean" ["RectangularH3.Backwards107.oddShortTailHit2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd6ShortShiftCut2159.olean" ["RectangularH3.Backwards107.odd6ShortShiftHit2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterBelowQSymbolic2159.olean" ["RectangularH3.Backwards107.belowQSymbolicHit2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis10BelowSplitCut2113.olean" ["RectangularH3.Backwards107.firstAxis10BelowSplitHit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis9BelowSplitCut2113.olean" ["RectangularH3.Backwards107.firstAxis9BelowSplitHit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd7ShortShiftCut2113.olean" ["RectangularH3.Backwards107.odd7ShortShiftHit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis556Cut2113.olean" ["RectangularH3.Backwards107.firstAxis556Hit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralEvenT2Cut2113.olean" ["RectangularH3.Backwards107.evenT2ShiftHit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralEvenShortShiftCut2033.olean" ["RectangularH3.Backwards107.evenShortShiftHit2033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis7ShortShiftCut2033.olean" ["RectangularH3.Backwards107.firstAxis7ShortShiftHit2033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis469Cut2033.olean" ["RectangularH3.Backwards107.firstAxis469Hit2033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis447CutPureRoster1858.olean" ["RectangularH3.Backwards107.firstAxis447Hit1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PureNumericRoster1858.olean" ["RectangularH3.EarlyTransport46.PureNumericRoster1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialPureNumericRoster1858.olean" ["RectangularH3.Backwards107.pureNumericRosterHit1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenPureQuotaPhysical1858.olean" ["RectangularH3.EarlyTransport46.EvenPureQuota1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialEvenPureQuota1858.olean" ["RectangularH3.Backwards107.evenPureQuotaHit1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialCenteredPureQuotaPair1858.olean" ["RectangularH3.Backwards107.centeredPureQuotaPairHit1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterP38WideG9Centered1571818.olean" ["RectangularH3.Backwards107.centered157Hit1818"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD242772AfterP370203.olean" ["RectangularH3.Backwards107.fixedD242772Hit0203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2AfterG290203.olean" ["RectangularH3.Backwards107.fixedD242566Hit0203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialG29AfterP350203.olean" ["RectangularH3.Backwards107.fixedG29Hit0203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialBandAfterP340027.olean" ["RectangularH3.Backwards107.fixedBandHit0027"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2SecondPressure0005.olean" ["RectangularH3.Backwards107.d2SixElevenHit0005"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2FirstPressure0005.olean" ["RectangularH3.Backwards107.d2FirstPressureHit0005"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD24x5x82342.olean" ["RectangularH3.Backwards107.d2Literal458Hit2342"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PencilMatchingGate2342.olean" ["RectangularH3.ShortPencil.Wide.MixedThreeGate2342"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialMixedThree2342.olean" ["RectangularH3.Backwards107.mixedPencilActualHit2342"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PencilOddGate2320.olean" ["RectangularH3.ShortPencil.Wide.OddGate2320"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialOddPencil2320.olean" ["RectangularH3.Backwards107.oddPencilActualHit2320"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveRemainder2258.olean" ["RectangularH3.Backwards107.remainderActualHit2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EarlyBalancedOwners100.olean" ["RectangularH3.EarlyTransport46.balancedOwner100"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EarlyThirdAnalyticBalance100.olean" ["RectangularH3.EarlyTransport46.thirdX100"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveBalancedQuota2258.olean" ["RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/D8Plateau2232.olean" ["RectangularH3.Backwards107.d8PaperHit2232"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialBalancedQuotas2232.olean" ["RectangularH3.Backwards107.balancedQuotaHit2232"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterHigherStaticBudget2018.olean" ["RectangularH3.Backwards107.higherStaticBudgetHit2018"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/HigherWideSqrtScope1828Thin1419.olean" ["RectangularH3.Backwards107.higherWideSqrtHit1828"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aD7FixedRank1031.olean" ["RectangularH3.Backwards107.case3aD7FixedRankHit1031"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aD9Plateau1031.olean" ["RectangularH3.Backwards107.case3aD9FixedRankHit1031"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/MatchingCases.olean" ["RectangularH3.Boundary.Matching.maxOwners", "RectangularH3.Boundary.Matching.Gate", "RectangularH3.Boundary.Matching.Covers"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterAllBoundaryMatching0702.olean" ["RectangularH3.Backwards107.allBoundaryMatchingHit0702"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/MidSpareCritical.olean" ["RectangularH3.Packet.Multi.Spare.Slice"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PencilWideGate.olean" ["RectangularH3.ShortPencil.Wide.slots", "RectangularH3.ShortPencil.Wide.Gate", "RectangularH3.ShortPencil.Wide.Certified"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterAllPencilSpare0243.olean" ["RectangularH3.Backwards107.allPencilSpareHit0243"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ArchiveWingConstructiveNext.olean" ["RectangularH3.Backwards107.archiveWingConstructiveHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterCenteredAndBandCheap0158.olean" ["RectangularH3.Backwards107.bandCheapHit0158"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterCenteredSevenWidths0115.olean" ["RectangularH3.Backwards107.centeredSevenPairedHit0115"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdFiniteOverlapRecovered.olean" ["RectangularH3.ThirdGapRecovered.historicalNegative"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["RectangularH3.Backwards107.finiteNegative387HitNext", "RectangularH3.Backwards107.full"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterSpareSixOne.olean" ["RectangularH3.Backwards107.sixOneActualHit"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdAllFour.olean" ["RectangularH3.Backwards107.thirdAllFourHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterArchiveBinary.olean" ["RectangularH3.Backwards107.thirdArchiveBinaryHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdArchiveOutsideNext.olean" ["RectangularH3.Backwards107.thirdArchiveOutsideHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdDirectFour.olean" ["RectangularH3.Backwards107.thirdDirectFourHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterG9Pure.olean" ["RectangularH3.Backwards107.thirdG9PureHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Matching.olean" ["RectangularH3.Backwards107.thirdMatchingResidueHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterMatchingPencil.olean" ["RectangularH3.Backwards107.thirdPencilHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterPencilSpare.olean" ["RectangularH3.Backwards107.thirdSpareOwnerHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWideNonFour.olean" ["RectangularH3.Backwards107.thirdWideNonFourHitNext"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingG9Pure2305.olean" ["RectangularH3.Backwards107.thirdWingG9PureHit2305"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA14First2329.olean" ["RectangularH3.Backwards107.thirdWingThinA14FirstHit2329"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA14Second2348.olean" ["RectangularH3.Backwards107.thirdWingThinA14SecondHit2348"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA15First0004.olean" ["RectangularH3.Backwards107.thirdWingThinA15FirstHit0004"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA15Second0004.olean" ["RectangularH3.Backwards107.thirdWingThinA15SecondHit0004"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA15Third0024.olean" ["RectangularH3.Backwards107.thirdWingThinA15ThirdHit0024"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterAllBoundaryMatching0702.olean" ["RectangularH3.Backwards107.scopeAfterAllPencilSpare0702"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA16First0718.olean" ["RectangularH3.Backwards107.thirdWingA16FirstHit0718"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA16Second0734.olean" ["RectangularH3.Backwards107.scopeAfterWingA16First0734", "RectangularH3.Backwards107.thirdWingA16SecondHit0734"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA16Third0749.olean" ["RectangularH3.Backwards107.scopeAfterWingA16Second0749", "RectangularH3.Backwards107.thirdWingA16ThirdHit0749"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA16Fourth0808.olean" ["RectangularH3.Backwards107.scopeAfterWingA16Third0808", "RectangularH3.Backwards107.thirdWingA16FourthHit0808"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA16Fifth0828.olean" ["RectangularH3.Backwards107.scopeAfterWingA16Fourth0828", "RectangularH3.Backwards107.thirdWingA16FifthHit0828"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aRootReduction0848.olean" ["RectangularH3.Backwards107.scopeBeforeCase3a0848"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA17First0910.olean" ["RectangularH3.Backwards107.thirdWingA17FirstHit0910"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA17Second0925.olean" ["RectangularH3.Backwards107.scopeAfterThirdWingA17First0925", "RectangularH3.Backwards107.thirdWingA17SecondHit0925"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17SecondAndCase3aLowInteger0925.olean" ["RectangularH3.Backwards107.scopeBeforeCase3aLowIntegerCombined0925"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aLowInteger0925.olean" ["RectangularH3.Backwards107.sharedSpineCase3aLowIntegerHit0925"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17SecondAndCase3aLowInteger0925.olean" ["RectangularH3.Backwards107.scopeAfterCase3aLowIntegerCombined0925"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aTwoInteger0941.olean" ["RectangularH3.Backwards107.sharedSpineCase3aTwoIntegerHit0941"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterCase3aTwoInteger0941.olean" ["RectangularH3.Backwards107.scopeAfterCase3aTwoInteger0941"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Case3aScope0848.olean" ["RectangularH3.Backwards107.sharedSpineCase3aHighHit0848"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17SecondLowAndHighInteger0941.olean" ["RectangularH3.Backwards107.sharedSpineCase3aHighIntegerHit0941"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterCase3aTwoAndHighInteger0941.olean" ["RectangularH3.Backwards107.scopeAfterCase3aTwoAndHighInteger0941"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA17Third0959.olean" ["RectangularH3.Backwards107.thirdWingA17ThirdHit0959", "RectangularH3.Backwards107.scopeAfterThirdWingA17Third0959"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddSecondActual1000.olean" ["RectangularH3.Backwards107.sharedSpineCase3aTwoOddResidualHit1000"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17ThirdAndCase3aTwoOdd1000.olean" ["RectangularH3.Backwards107.scopeAfterCase3aTwoOddA17Third1000"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA17Fourth1015.olean" ["RectangularH3.Backwards107.thirdWingA17FourthHit1015", "RectangularH3.Backwards107.scopeAfterThirdWingA17Fourth1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17FourthAndCase3aD91031.olean" ["RectangularH3.Backwards107.scopeAfterCase3aD9A17Fourth1031"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterThirdWingA17FifthD9Transferred1031.olean" ["RectangularH3.Backwards107.thirdWingA17FifthD9Hit1031", "RectangularH3.Backwards107.scopeAfterThirdWingA17FifthD91031"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterA17FifthD9AndD71104.olean" ["RectangularH3.Backwards107.scopeAfterA17FifthD9AndD71104"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterHigherWideSqrt1854.olean" ["RectangularH3.Backwards107.scopeAfterHigherWideSqrt1828"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterHigherStaticBudget2018.olean" ["RectangularH3.Backwards107.scopeBeforeHigherStaticBudget2018", "RectangularH3.Backwards107.scopeAfterHigherStaticBudget2018"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialA17Next52018.olean" ["RectangularH3.Backwards107.wingA17Next5Hit2018", "RectangularH3.Backwards107.scopeAfterA17Next52018"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialA17Next62018.olean" ["RectangularH3.Backwards107.wingA17Next6Hit2018", "RectangularH3.Backwards107.scopeAfterA17Next62018"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialA17Last2232.olean" ["RectangularH3.Backwards107.wingA17LastHit2232", "RectangularH3.Backwards107.scopeAfterA17Last2232"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialBalancedQuotas2232.olean" ["RectangularH3.Backwards107.scopeAfterBalancedQuotas2232"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterBalancedD8Paper2232.olean" ["RectangularH3.Backwards107.scopeAfterBalancedD8Paper2232"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveBalancedQuota2258.olean" ["RectangularH3.Backwards107.scopeAfterAdaptiveBalanced2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveSecond2258.olean" ["RectangularH3.Backwards107.integerSecondActualHit2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialOddSecond2258.olean" ["RectangularH3.Backwards107.oddSecondActualHit2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveSecond2258.olean" ["RectangularH3.Backwards107.secondActualHit2258", "RectangularH3.Backwards107.scopeAfterAdaptiveSecond2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAdaptiveRemainder2258.olean" ["RectangularH3.Backwards107.scopeAfterAdaptiveRemainder2258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialSmallSecond2320.olean" ["RectangularH3.Backwards107.smallSecondActualHit2320", "RectangularH3.Backwards107.scopeAfterSmallSecond2320"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialOddPencil2320.olean" ["RectangularH3.Backwards107.scopeAfterOddPencil2320"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialMixedThree2342.olean" ["RectangularH3.Backwards107.scopeAfterMixedThree2342"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialMixedD2Literal2342.olean" ["RectangularH3.Backwards107.scopeAfterMixedD2Literal2342"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2FirstPressure0005.olean" ["RectangularH3.Backwards107.scopeAfterD2FirstPressure0005"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2SecondPressure0005.olean" ["RectangularH3.Backwards107.scopeAfterD2SixEleven0005"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialBandAfterP340027.olean" ["RectangularH3.Backwards107.scopeAfterBand0027"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialG29AfterP350203.olean" ["RectangularH3.Backwards107.scopeAfterG290203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD2AfterG290203.olean" ["RectangularH3.Backwards107.scopeAfterG29D2425660203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialD242772AfterP370203.olean" ["RectangularH3.Backwards107.scopeAfterG29D2Both0203"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdG9EvenWideValidP371300.olean" ["RectangularH3.Backwards107.thirdG9EvenWideHitP371300"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdG9MixedValid1702.olean" ["RectangularH3.Backwards107.thirdG9MixedHit1702"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdG9OddWideValid1444.olean" ["RectangularH3.Backwards107.thirdG9OddWideHit1444"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterP38AllWideG91818.olean" ["RectangularH3.Backwards107.scopeAfterP38AllWideG91818"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterP38WideG9Centered1571818.olean" ["RectangularH3.Backwards107.scopeAfterP38WideG9Centered1571818"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialCenteredPureQuotaPair1858.olean" ["RectangularH3.Backwards107.scopeAfterCenteredPureQuotaPair1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialEvenPureQuota1858.olean" ["RectangularH3.Backwards107.scopeAfterEvenPureQuota1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialPureNumericRoster1858.olean" ["RectangularH3.Backwards107.scopeAfterPureNumericRoster1858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis447CutPureRoster1858.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis4471858"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis469Cut2033.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis4692033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis7ShortShiftCut2033.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis7ShortShift2033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralEvenShortShiftCut2033.olean" ["RectangularH3.Backwards107.scopeAfterEvenShortShift2033"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralEvenT2Cut2113.olean" ["RectangularH3.Backwards107.scopeAfterEvenT2Shift2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis556Cut2113.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis5562113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd7ShortShiftCut2113.olean" ["RectangularH3.Backwards107.scopeAfterOdd7ShortShift2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis9BelowSplitCut2113.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis9BelowSplit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis10BelowSplitCut2113.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis10BelowSplit2113"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterBelowQSymbolic2159.olean" ["RectangularH3.Backwards107.scopeAfterBelowQSymbolic2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd6ShortShiftCut2159.olean" ["RectangularH3.Backwards107.scopeAfterOdd6ShortShift2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OfficialAfterOddShortTail2159.olean" ["RectangularH3.Backwards107.scopeAfterOddShortTail2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddFourShortShiftCut2159.olean" ["RectangularH3.Backwards107.scopeAfterOddFourShortShift2159"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourShortCut2253.olean" ["RectangularH3.Backwards107.scopeAfterFourShortShift2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/BelowTwoCut2253.olean" ["RectangularH3.Backwards107.scopeAfterBelowTwoSymbolic2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Odd5AfterBelowTwoCut2253.olean" ["RectangularH3.Backwards107.scopeAfterOdd5ShortShift2253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/BelowThree15Cut2333.olean" ["RectangularH3.Backwards107.scopeAfterBelowThree15_2333"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddT2Actual6713AfterBelowThreeCut2333.olean" ["RectangularH3.Backwards107.scopeAfterOddT2Residual67132253"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddSevenT4AfterOddT2ResidualCut2333.olean" ["RectangularH3.Backwards107.scopeAfterOddSevenT42333"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FirstAxis557Cut0058.olean" ["RectangularH3.Backwards107.scopeAfterFirstAxis5570058"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenSmallShortCut0058.olean" ["RectangularH3.Backwards107.scopeAfterEvenSmallShort0058"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenOwnerTwoAltCut0143.olean" ["RectangularH3.Backwards107.scopeAfterEvenOwnerTwoAlt0143"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/LowerOddBoundaryCutP250225.olean" ["RectangularH3.Backwards107.scopeAfterLowerOddBoundary0225"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Noncyclic7914CutP260258.olean" ["RectangularH3.Backwards107.scopeAfterNoncyclic79140258"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/CyclicShiftCutP270338.olean" ["RectangularH3.Backwards107.scopeAfterCyclicShift0338"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ActiveShiftCutP280338.olean" ["RectangularH3.Backwards107.scopeAfterActiveShift0338"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GroupedShiftCutP290411.olean" ["RectangularH3.Backwards107.scopeAfterGroupedShift0411"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddFiveCutP300411.olean" ["RectangularH3.Backwards107.scopeAfterOddFiveBottom0411"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenFiveCutP310450.olean" ["RectangularH3.Backwards107.scopeAfterEvenFiveBottom0450"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GapTwoCutP320534.olean" ["RectangularH3.Backwards107.scopeAfterGapTwoOdd0534"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/G9FullOddRankTop0615.olean" ["RectangularH3.Backwards107.thirdG9FullRankTopHit0615"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/G9FullCutP330615.olean" ["RectangularH3.Backwards107.scopeAfterG9FullRankTop0615"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/EvenGapCutP340615.olean" ["RectangularH3.Backwards107.scopeAfterGapTwoEven0615"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Seven7717Valid0711.olean" ["RectangularH3.Backwards107.seven7717Hit0711"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Seven7717CutP350711.olean" ["RectangularH3.Backwards107.scopeAfterSeven77170711"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five1014CutP360812.olean" ["RectangularH3.Backwards107.scopeAfterFive10140812"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five1216CutP370853.olean" ["RectangularH3.Backwards107.scopeAfterFive12160853"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Five812CutP380853.olean" ["RectangularH3.Backwards107.scopeAfterFive8120853"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1CutP390933.olean" ["RectangularH3.Backwards107.scopeAfterFourFirstExcess0933"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FiveS1CutP401015.olean" ["RectangularH3.Backwards107.scopeAfterFiveFirstExcess1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1ShortCutP411015.olean" ["RectangularH3.Backwards107.scopeAfterFourFirstExcessShort1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/GeneralS1CutP421015.olean" ["RectangularH3.Backwards107.scopeAfterGeneralFirstExcess1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1ShortCut/GeneralS1ShortCutP431015.olean" ["RectangularH3.Backwards107.scopeAfterGeneralFirstExcessShort1015"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.H3Exact", "RectangularH3.GridSpan"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["RectangularH3.Backwards107.Goal", "RectangularH3.Backwards107.Valid", "RectangularH3.Backwards107.Ends", "RectangularH3.Backwards107.All", "RectangularH3.Backwards107.all_iff_ends._proof_1_1"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.ComplexSpan", "RectangularH3.SpanAt"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GridBase.olean" ["ResearchVerification.Friedland.BoundedGrid.Grid.degree_det", "ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing", "ResearchVerification.Friedland.BoundedGrid.Grid.quadratic_matrix", "ResearchVerification.Friedland.BoundedGrid.bounded_of_witness.match_1_1", "ResearchVerification.Friedland.BoundedGrid.bounded_of_witness.match_1_10", "ResearchVerification.Friedland.BoundedGrid.bounded_of_witness.match_1_3", "ResearchVerification.Friedland.BoundedGrid.bounded_of_witness.match_1_5", "ResearchVerification.Friedland.BoundedGrid.bounded_of_witness"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.grid_of_complex"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Plateau.olean" ["RectangularH3.span_project_last", "RectangularH3.grid_on_smaller_critical_plateau"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["_private.ThirdOfficialAfterRestored387Ends.0.RectangularH3.Backwards107.reach._proof_1_1", "_private.ThirdOfficialAfterRestored387Ends.0.RectangularH3.Backwards107.reach._proof_1_2", "_private.ThirdOfficialAfterRestored387Ends.0.RectangularH3.Backwards107.reach._proof_1_3", "_private.ThirdOfficialAfterRestored387Ends.0.RectangularH3.Backwards107.reach._proof_1_4", "_private.ThirdOfficialAfterRestored387Ends.0.RectangularH3.Backwards107.reach", "RectangularH3.Backwards107.all_iff_ends", "RectangularH3.Backwards107.afterHit_iff"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.exact_iff_grid"]
run_cmd x2ReplayScope1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["RectangularH3.Backwards107.official_iff_ends"]
#print axioms RectangularH3.Backwards107.all_iff_ends
#print axioms RectangularH3.Backwards107.afterHit_iff
#print axioms RectangularH3.Backwards107.official_iff_ends
