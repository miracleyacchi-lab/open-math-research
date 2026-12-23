module
public import ModularFirstExcessValid1059
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed001059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/MixedShortHit0853.olean" ["RectangularH3.Backwards107.mixedShortHit0853._proof_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/MixedArithmetic0/MixedShortArithmeticGrid1015.olean" ["RectangularH3.Backwards107.grid_of_mixed_short_hit1015._proof_1_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/MixedShortHit0853.olean" ["RectangularH3.Backwards107.mixedShortHit0853"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.CotypeCoord1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerAssignment1444.olean" ["RectangularH3.X2.CotypeOwnerSlot1444"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.LiteralDonor0134", "RectangularH3.X2.LiteralDonor0134.slope", "RectangularH3.X2.LiteralDonor0134.y"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.NativeKernelCondition0203._proof_1", "RectangularH3.X2.NativeKernelCondition0203._proof_2"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134", "RectangularH3.X2.X2RawReceiver0134.donor", "RectangularH3.X2.X2RawReceiver0134.w"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeKernelFrame0203.olean" ["RectangularH3.X2.nativeBasicLift0203._proof_1", "RectangularH3.X2.nativeBasicLift0203._proof_2", "RectangularH3.X2.nativeBasicLift0203", "RectangularH3.X2.nativeFullY0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.NativeKernelCondition0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.Site0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.anchor"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.YTopSplit0203._proof_1", "RectangularH3.X2.YTopSplit0203", "RectangularH3.X2.ZTopSplit0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.normalizedQuot0203._proof_1", "RectangularH3.X2.normalizedQuot0203._proof_2", "RectangularH3.X2.frameTop0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.nativeYMarked0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.LiteralDonor0134.z"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.nativeZUsed0203", "RectangularH3.X2.NativePivotGuard0203", "RectangularH3.X2.NativePivotGuard0203.yTop"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.wc", "RectangularH3.X2.X2RawReceiver0134.wp"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.frameTail0203", "RectangularH3.X2.normalizedQuot0203", "RectangularH3.X2.actualNormalizedQuot0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.PrimaryMark0134", "RectangularH3.X2.SecondaryMark0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.coreMark0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeNeighborQuot1702.olean" ["RectangularH3.X2.cotypeNeighborQuot1702._proof_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotypeOwnerEval1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeNeighborQuot1702.olean" ["_private.X2CotypeNeighborQuot1702.0.RectangularH3.X2.cotypePlane1702._proof_1", "_private.X2CotypeNeighborQuot1702.0.RectangularH3.X2.cotypePlane1702", "RectangularH3.X2.cotypeNeighborQuot1702._proof_2", "RectangularH3.X2.cotypeNeighborQuot1702._proof_3", "RectangularH3.X2.cotypeNeighborQuot1702._proof_4", "RectangularH3.X2.cotypeNeighborQuot1702._proof_5", "_private.X2CotypeNeighborQuot1702.0.RectangularH3.X2.cotype_neighbor_dim1702._proof_1_1", "_private.X2CotypeNeighborQuot1702.0.RectangularH3.X2.cotype_neighbor_dim1702", "RectangularH3.X2.cotypeNeighborQuot1702"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOriginalThirdSeed1702.olean" ["RectangularH3.X2.cotypeOriginalThirdSplit1702._proof_1", "RectangularH3.X2.cotypeOriginalThirdSplit1702._proof_2", "RectangularH3.X2.cotypeOriginalThirdSplit1702"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalKernelPivot0203.olean" ["RectangularH3.X2.actualPivotInsertion0203", "RectangularH3.X2.physicalKernelNumerator0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeIntersectionNumerator1352.olean" ["RectangularH3.X2.cotypeIntersectionNumerator1352", "RectangularH3.X2.cotypeUniversalIntersection1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.NativeCoord0203", "RectangularH3.X2.decodeNative0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.literalCoreColumn0134.match_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.ordinary0134", "RectangularH3.X2.LiteralDonor0134.speed", "RectangularH3.X2.primaryDifference0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.PrimaryMark0134.casesOn", "RectangularH3.X2.primaryMarkPerm0134.match_1", "RectangularH3.X2.primaryColumn0134", "RectangularH3.X2.SecondaryMark0134.casesOn", "RectangularH3.X2.secondaryColumn0134.match_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SlopeLabelOrbit0113.olean" ["RectangularH3.X2.slopeDiagonal0113"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.secondaryDifference0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.secondaryColumn0134", "RectangularH3.X2.literalCoreColumn0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.core"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualFullFreeOrbit0134.olean" ["RectangularH3.X2.rawBasic0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeFixedBasicRank0534.olean" ["RectangularH3.X2.nativeFixedBasicMat0534"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.LiteralDonor0134.project"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.NativePivotGuard0203.zTop", "RectangularH3.X2.normalizedPhysicalRow0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeBasicSlopeClear1419.olean" ["RectangularH3.X2.cotypeBasicDelta1419", "RectangularH3.X2.cotypeBasicCleared1419"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullOutOrbit1444.olean" ["RectangularH3.X2.cotypeBasicLift1444"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullOutSource1444.olean" ["RectangularH3.X2.cotypeFullOutSource1444"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeTargetAction1419.olean" ["RectangularH3.X2.cotypeTarget1419"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.NativeCoord0203.casesOn"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeNativeCoordinates1419.olean" ["RectangularH3.X2.x2CotypeNativeCoordinates1419.match_1", "RectangularH3.X2.x2CotypeNativeCoordinates1419"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeMixedNativeOrigin2253.olean" ["RectangularH3.X2.x2CotypeMixedNativeChart2253"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperAmbientReceiver0225.olean" ["RectangularH3.X2.x2LiteralOwnerMatrix0225"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeOrbit0338.olean" ["RectangularH3.X2.x2MixedOwnerSource0338"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77AugRead0450.olean" ["RectangularH3.X2.x2MixedSource77Aug0450"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/EarlyBalancedOwners100.olean" ["RectangularH3.EarlyTransport46.floor_increment100._proof_1_1", "RectangularH3.EarlyTransport46.floor_increment100", "RectangularH3.EarlyTransport46.balanced_owner_bounds100"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExactCounts0113.olean" ["RectangularH3.X1.ownerCounts0113"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawCoordinateRelabel0113.olean" ["RectangularH3.X2.coordinateDiagonal._proof_1", "RectangularH3.X2.coordinateDiagonal._proof_2", "RectangularH3.X2.coordinateDiagonal"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0Card0134.olean" ["RectangularH3.X2.primarySumEquiv0134.match_1", "RectangularH3.X2.primarySumEquiv0134.match_3", "RectangularH3.X2.primarySumEquiv0134._proof_1", "RectangularH3.X2.primarySumEquiv0134._proof_2", "RectangularH3.X2.primarySumEquiv0134", "RectangularH3.X2.instFintypePrimaryMark0134_x2H0Card0134", "RectangularH3.X2.secondarySumEquiv0134.match_1", "RectangularH3.X2.secondarySumEquiv0134._proof_1", "RectangularH3.X2.secondarySumEquiv0134._proof_2", "RectangularH3.X2.secondarySumEquiv0134", "RectangularH3.X2.instFintypeSecondaryMark0134_x2H0Card0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadOntoAllBranches0330.olean" ["RectangularH3.X2.literalCoordinate0330"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OwnerWave0453.olean" ["RectangularH3.X2.ownerCoordinate0453", "RectangularH3.X2.ownerWave0453"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalRecord0450.olean" ["RectangularH3.X2.MarkedShortPhysical0450"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0Card0134.olean" ["RectangularH3.X2.primary_card0134", "RectangularH3.X2.primary_count_equation78_0134._proof_1_1", "RectangularH3.X2.primary_count_equation78_0134._proof_1_2", "RectangularH3.X2.primary_count_equation78_0134", "RectangularH3.X2.secondary_card0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2InitialOwnerSlopes1818.olean" ["RectangularH3.X2.x2InitialOwnerSlope1818"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.AllAugMarks0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedPivotNumerator0203.olean" ["RectangularH3.X2.Poly0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePolyReceiver0245.olean" ["RectangularH3.X2.NativeRing0245"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeLocalWitness2253.olean" ["RectangularH3.X2.cotypeMixedOwnerFrame2253"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotypeOwnerRaw1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.actualH0MarkNumerator0203.match_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralNumerators0134.olean" ["_private.X2LiteralNumerators0134.0.RectangularH3.X2.primaryFactor0134", "RectangularH3.X2.primaryDenominator0134", "_private.X2LiteralNumerators0134.0.RectangularH3.X2.clearColumn0134", "RectangularH3.X2.primaryNumerator0134", "_private.X2LiteralNumerators0134.0.RectangularH3.X2.secondaryFactor0134", "RectangularH3.X2.secondaryDenominator0134", "RectangularH3.X2.secondaryNumerator0134"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.actualH0MarkNumerator0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePolyReceiver0245.olean" ["RectangularH3.X2.nativeZPoly0245", "RectangularH3.X2.nativeJoinedZPoly0245", "RectangularH3.X2.nativeYPoly0245"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedPivotNumerator0203.olean" ["RectangularH3.X2.pivotQuotientNumerator0203"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawGraph0245.olean" ["RectangularH3.X2.rawGraphTop0245._proof_1", "RectangularH3.X2.rawGraphTop0245._proof_2", "RectangularH3.X2.splitPoly0245", "RectangularH3.X2.rawGraphTail0245", "RectangularH3.X2.rawGraphTop0245", "RectangularH3.X2.rawGraphNumerator0245"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePolyReceiver0245.olean" ["RectangularH3.X2.nativeProjectedPolynomial0245"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeProfileMatrix0245.olean" ["RectangularH3.X2.nativeProfileMatrix0245"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullPolynomialRead1444.olean" ["RectangularH3.X2.x2CotypeFullPolynomialFrame1444"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeMixedNativeOrigin2253.olean" ["RectangularH3.X2.x2CotypeMixedNativeOrigin2253"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeHInv0338.olean" ["RectangularH3.X2.x2MixedNativeGuard0338"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCoordinateWitness1352.olean" ["RectangularH3.X2.cotypeCoordinateFrame1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeLiteralTests1352.olean" ["RectangularH3.X2.cotypeTriple1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCoordinateWitness1352.olean" ["RectangularH3.X2.cotype_coordinate_injective1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotype_injective_generic1352._proof_1_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2GenericRankOrbits0113.olean" ["RectangularH3.X2.compress_at_witness_0113", "RectangularH3.X2.generic_rank_at_least_witness_0113"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotype_injective_generic1352", "_private.X2CotypeRawOpen1352.0.RectangularH3.X2.cotypeRawTable1352", "RectangularH3.X2.cotype_one_point1352", "RectangularH3.X2.cotype_owner_eval1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypePairWitness1352.olean" ["RectangularH3.X2.cotype_pair_coordinate_witness1352._proof_1_1", "RectangularH3.X2.cotype_pair_coordinate_witness1352._proof_1_2"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCoordinateWitness1352.olean" ["RectangularH3.X2.cotypeCoordinateFrame1352.eq_1"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypePairWitness1352.olean" ["_private.X2CotypePairWitness1352.0.RectangularH3.X2.coordinate_basis_range1352", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_1", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_3", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_2", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_4", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352", "RectangularH3.X2.cotype_pair_coordinate_witness1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotype_pair_eval1352", "RectangularH3.X2.cotype_pair_point1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeLiteralTests1352.olean" ["RectangularH3.X2.cotype_pair_test1352"]
run_cmd x2ReplayMixed001059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCoordinateWitness1352.olean" ["RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_1", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_10", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_11", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_12", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_13", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_14", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_15", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_16", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_17", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_18"]
#print axioms RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_18
