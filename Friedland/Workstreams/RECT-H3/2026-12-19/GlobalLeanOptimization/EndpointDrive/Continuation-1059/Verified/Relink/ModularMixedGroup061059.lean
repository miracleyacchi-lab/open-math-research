module
public import ModularMixedGroup05C1059
import all ModularMixedGroup001059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed061059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalShiftLayout0615.olean" ["RectangularH3.X2.x2_physical_shift_layout0615._proof_1_22", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_23", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_24", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_25", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_26", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_27", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_28", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_29", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_3", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_30", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_31", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_4", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_5", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_6", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_7", "_private.X2PhysicalShiftLayout0615.0.RectangularH3.X2.shift_offset_add0615", "RectangularH3.X2.x2_physical_shift_layout0615"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedShiftFamilyOfAtlas1015.olean" ["_private.X2MixedShiftFamilyOfAtlas1015.0.RectangularH3.X2.native_fixed_full_owner_congr0812", "RectangularH3.X2.x2_mixed_shift_family_of_atlas1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CommonMixedFullShift1015.olean" ["RectangularH3.X2.x2_common_mixed_full_shift1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualFullTable0711.olean" ["RectangularH3.X2.FullE0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeQuotientGuard0203.olean" ["RectangularH3.X2.NativeQuotGuard0203", "RectangularH3.X2.NativeQuotGuard0203.hP", "RectangularH3.X2.NativeQuotGuard0203.hQ", "RectangularH3.X2.NativeQuotGuard0203.kerY", "RectangularH3.X2.NativeQuotGuard0203.kerZ"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFullMenu0711.olean" ["RectangularH3.X2.ShortFullMenuLabel0711", "RectangularH3.X2.ShortFullMenuLabel0711.owner", "RectangularH3.X2.ShortFullMenuLabel0711.coeff", "RectangularH3.X2.shortFullMenu0711._proof_1", "RectangularH3.X2.shortFullMenu0711.match_1", "RectangularH3.X2.shortFullMenu0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualFullTable0711.olean" ["RectangularH3.X2.fullTableMenu0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.nativeYMarked0203.eq_1", "RectangularH3.X2.normalized_row_native_quot_guard0203"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFullMenu0711.olean" ["RectangularH3.X2.shortCollapsedRaw0711.match_1", "RectangularH3.X2.shortCollapsedRaw0711", "RectangularH3.X2.ShortFullMenuLabel0711.kind", "RectangularH3.X2.ShortFullMenuLabel0711.mark"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualFullTable0711.olean" ["RectangularH3.X2.shortFullActualL0711._proof_1", "RectangularH3.X2.shortFullActualL0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFullMenu0711.olean" ["RectangularH3.X2.shortMenuLead0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadingCoefficient0203.olean" ["RectangularH3.X2.primaryDifference0134.eq_1"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualRowTable0411.olean" ["RectangularH3.X2.short_actual_row_table0411._proof_1_2"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPrimaryPhysicalRead1741.olean" ["RectangularH3.X2.short_primary_physical_read1741"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortSecondaryPhysicalRead1702.olean" ["RectangularH3.X2.short_secondary_physical_read1702"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortSecondaryEtaPolynomial1818.olean" ["RectangularH3.X2.short_secondary_eta_polynomial1818"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortScaledColumn1858.olean" ["RectangularH3.X2.short_scaled_column1858"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortUnscaledColumn1858.olean" ["RectangularH3.X2.short_unscaled_column1858"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2HallPhysicalZeroBlocks1818.olean" ["RectangularH3.X2.hall_physical_zero_blocks1818"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2HallPhysicalWholeDet1858.olean" ["RectangularH3.X2.hall_physical_whole_det1858"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2HallRowDenominator0258.olean" ["RectangularH3.X2.x2_hall_same_row_denominator0258"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualRowTable0411.olean" ["RectangularH3.X2.short_actual_row_table0411"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortSlopeGuard1818.olean" ["RectangularH3.X2.short_all_slope_guard1818"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortCollapseGuard0711.olean" ["RectangularH3.X2.short_collapse_guard0711.match_1_1", "RectangularH3.X2.short_collapse_guard0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFixedEtaAxis0711.olean" ["RectangularH3.X2.short_fixed_eta_axis0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortMenuCompensators0711.olean" ["RectangularH3.X2.short_full_menu_compensators0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFullMenu0711.olean" ["RectangularH3.X2.short_full_menu_lead_eq0711", "RectangularH3.X2.short_full_menu_lead_injective0711._proof_1_1", "RectangularH3.X2.short_full_menu_lead_injective0711", "RectangularH3.X2.shortFullMenu0711.eq_1", "RectangularH3.X2.shortFullMenu0711.eq_10", "RectangularH3.X2.shortFullMenu0711.eq_2", "RectangularH3.X2.shortFullMenu0711.eq_3", "RectangularH3.X2.shortFullMenu0711.eq_4", "RectangularH3.X2.shortFullMenu0711.eq_5", "RectangularH3.X2.shortFullMenu0711.eq_6", "RectangularH3.X2.shortFullMenu0711.eq_7", "RectangularH3.X2.shortFullMenu0711.eq_8", "RectangularH3.X2.shortFullMenu0711.eq_9"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortFullMenuGuards0711.olean" ["RectangularH3.X2.short_full_menu_typed_guards0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortActualFullTable0711.olean" ["RectangularH3.X2.short_full_actual_table0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortTopFamily0812.olean" ["RectangularH3.X2.ShortTopMark0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTangentLiteral2258.olean" ["RectangularH3.G29OneTarget.pureCyclic2258"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalFamily0812.olean" ["RectangularH3.X2.shortPhysicalColumn0812._proof_1", "RectangularH3.X2.shortVel0812", "RectangularH3.X2.shortTilt0812", "RectangularH3.X2.shortPhysicalColumn0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTensorHead2320.olean" ["RectangularH3.G29OneTarget.physicalPairCoordinates2320._proof_1", "RectangularH3.G29OneTarget.physicalPairCoordinates2320._proof_2", "RectangularH3.G29OneTarget.physicalPairCoordinates2320._proof_3", "RectangularH3.G29OneTarget.physicalPairCoordinates2320._proof_4", "RectangularH3.G29OneTarget.physicalPairCoordinates2320"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2QuarticPhysicalRow0245.olean" ["RectangularH3.X2.quarticNativeRow0245._proof_1", "RectangularH3.X2.quarticNativeRow0245._proof_2", "RectangularH3.X2.quarticNativeRow0245", "RectangularH3.X2.quarticPhysicalRead0245._proof_1", "RectangularH3.X2.quarticPhysicalRead0245._proof_2", "RectangularH3.X2.quarticPhysicalRead0245"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortProjection0812.olean" ["RectangularH3.X2.shortPairCoordinates0812._proof_1", "RectangularH3.X2.shortPairCoordinates0812._proof_2", "RectangularH3.X2.shortPairCoordinates0812._proof_3", "RectangularH3.X2.shortPairCoordinates0812", "RectangularH3.X2.shortProjection0812._proof_1", "RectangularH3.X2.shortProjection0812._proof_2", "RectangularH3.X2.shortProjection0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPolynomialFamily0812.olean" ["RectangularH3.X2.shortResidualPoly0812._proof_1", "RectangularH3.X2.shortResidualPoly0812._proof_2", "RectangularH3.X2.shortResidualPoly0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalFamily0812.olean" ["RectangularH3.X2.shortSiteX0812", "RectangularH3.X2.shortSiteY0812", "RectangularH3.X2.shortSiteZ0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortTopFamily0812.olean" ["RectangularH3.X2.shortTopColumn0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPolynomialFamily0812.olean" ["RectangularH3.X2.shortTopPoly0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTangentLiteral2258.olean" ["RectangularH3.G29OneTarget.tangent_column_mem2258", "RectangularH3.G29OneTarget.first_arm_mem2258", "RectangularH3.G29OneTarget.second_arm_mem2258", "RectangularH3.G29OneTarget.third_arm_mem2258", "RectangularH3.G29OneTarget.native_secant_col_mem2258"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalSecant1702.olean" ["RectangularH3.X2.short_physical_secant1702"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalFamily0812.olean" ["RectangularH3.X2.short_physical_column_mem0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPolynomialFamily0812.olean" ["RectangularH3.X2.short_residual_poly_read0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortProjection0812.olean" ["RectangularH3.X2.short_pair_coordinates_tmul0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTensorHead2320.olean" ["RectangularH3.G29OneTarget.physical_pair_coordinates_tmul2320"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2QuarticPhysicalRow0245.olean" ["RectangularH3.X2.quartic_physical_read_pure_0245"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalSecantRow1741.olean" ["RectangularH3.X2.short_physical_secant_row1741"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortResidualRead0812.olean" ["RectangularH3.X2.short_diff_projection0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortProjection0812.olean" ["RectangularH3.X2.short_projection_pure0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortTableRead0812.olean" ["RectangularH3.X2.short_table_physical_read0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTangentLiteral2258.olean" ["RectangularH3.G29OneTarget.pureCyclic2258.eq_1"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortTopFamily0812.olean" ["RectangularH3.X2.short_top_column_mem0812.match_1_1", "RectangularH3.X2.short_top_column_mem0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTensorHead2320.olean" ["RectangularH3.G29OneTarget.predecessor_strip_complete2320"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortProjection0812.olean" ["RectangularH3.X2.shortHeadInsert0812._proof_1", "RectangularH3.X2.shortHeadInsert0812._proof_2", "RectangularH3.X2.shortHeadInsert0812", "RectangularH3.X2.short_head_insert_pure0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/CyclicTensorHead2320.olean" ["RectangularH3.G29OneTarget.tensor_head_contains_exact_ker2320"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortProjection0812.olean" ["RectangularH3.X2.short_head_insert_reconstruct0812", "RectangularH3.X2.short_projection_kernel_of_strips0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortTopKernel0812.olean" ["RectangularH3.X2.short_top_kernel0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPolynomialFamily0812.olean" ["RectangularH3.X2.short_top_poly_read0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortAxisGrid0812.olean" ["RectangularH3.X2.short_grid_of_actual_axis0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalExit0812.olean" ["RectangularH3.X2.short_grid_of_native_all_full0812"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2GridOfMixedPhysical1015.olean" ["RectangularH3.X2.x2_grid_of_mixed_physical1015._proof_1_1", "RectangularH3.X2.x2_grid_of_mixed_physical1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedOwnerOutKernel0450.olean" ["RectangularH3.X2.x2_mixed_owner_out_kernel0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedChartOutKernel0450.olean" ["RectangularH3.X2.x2_mixed_chart_out_kernel0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualAllOwnerOutGeneric0711.olean" ["RectangularH3.X2.x2_actual_all_owner_out_generic0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedMarkedComplementOpen0450.olean" ["RectangularH3.X2.x2_mixed_marked_complement_open0450._sparseCasesOn_1_1", "RectangularH3.X2.x2_mixed_marked_complement_open0450.match_1_1", "RectangularH3.X2.x2_mixed_marked_complement_open0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedShiftOutOfFamily1015.olean" ["RectangularH3.X2.x2_mixed_shift_out_of_family1015._proof_1_1", "RectangularH3.X2.x2_mixed_shift_out_of_family1015._proof_1_2", "RectangularH3.X2.x2_mixed_shift_out_of_family1015._proof_1_3"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77AugRead0450.olean" ["RectangularH3.X2.x2MixedSource77AugPoly0450", "RectangularH3.X2.x2_mixed_source_77_aug_poly_read0450", "RectangularH3.X2.x2_mixed_source_77_aug_rank0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77Dims0450.olean" ["RectangularH3.X2.x2_mixed_source_77_dims0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77RankIff0450.olean" ["RectangularH3.X2.x2_mixed_source_77_rank_iff0450._proof_1_1", "RectangularH3.X2.x2_mixed_source_77_rank_iff0450._proof_1_2", "RectangularH3.X2.x2_mixed_source_77_rank_iff0450._proof_1_3", "RectangularH3.X2.x2_mixed_source_77_rank_iff0450._proof_1_4", "RectangularH3.X2.x2_mixed_source_77_rank_iff0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77RawOpen0450.olean" ["RectangularH3.X2.x2_mixed_source_77_raw_open0450._proof_1_1"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NoneSource77Rank0450.olean" ["RectangularH3.X2.x2_none_source_77_rank0450._proof_1_1", "RectangularH3.X2.x2_none_source_77_rank0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNoneReceiverSource0225.olean" ["RectangularH3.X2.cotypeBasicLift1444.eq_1"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PointedSource77Explicit0450.olean" ["RectangularH3.X2.x2_pointed_source_77_explicit0450._proof_1_1", "RectangularH3.X2.x2_pointed_source_77_explicit0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSource77RawOpen0450.olean" ["_private.X2MixedSource77RawOpen0450.0.RectangularH3.X2.eval_option_X_0711", "RectangularH3.X2.x2_mixed_source_77_raw_open0450"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedShiftOutOfFamily1015.olean" ["RectangularH3.X2.x2_mixed_shift_out_of_family1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedActualYTop0411.olean" ["RectangularH3.X2.nativeFullY0203.eq_1"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortMenuCompensators0711.olean" ["RectangularH3.X2.x2_mixed_native_coeff_mem0711"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedShiftPhysicalOfOut1015.olean" ["RectangularH3.X2.x2_mixed_shift_physical_of_out1015._proof_1_1", "RectangularH3.X2.x2_mixed_shift_physical_of_out1015._proof_1_3", "RectangularH3.X2.x2_mixed_shift_physical_of_out1015._proof_1_4", "_private.X2MixedShiftPhysicalOfOut1015.0.RectangularH3.X2.native_basic_diagonal_image_all_marks0812", "RectangularH3.X2.x2_mixed_shift_physical_of_out1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedShortGrid1015.olean" ["RectangularH3.X2.x2_grid_of_mixed_short1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/MixedArithmetic0/MixedShortArithmeticGrid1015.olean" ["RectangularH3.Backwards107.grid_of_mixed_short_hit1015"]
run_cmd x2ReplayMixed061059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/MixedValid0/MixedShortValid1015.olean" ["RectangularH3.Backwards107.valid_mixed_short1015"]
#print axioms RectangularH3.Backwards107.valid_mixed_short1015
