module
public import ModularMixedGroup031059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed041059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalCoreRank0134.olean" ["_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134._proof_1", "_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134._proof_2", "_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134._proof_3", "_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134._proof_4", "_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134._proof_5", "_private.X2PhysicalCoreRank0134.0.RectangularH3.X2.receiverFlip0134", "RectangularH3.X2.actualReceiverEquiv0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2TwoSlopePairs0134.olean" ["RectangularH3.X2.PairLabels0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMassLabelsKernel1949.olean" ["RectangularH3.X2.actual_mass_labels_kernel1949._proof_1_1", "RectangularH3.X2.actual_mass_labels_kernel1949._proof_1_2"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AnchorLabelDefs1949.olean" ["RectangularH3.X2.anchorNeg1858", "RectangularH3.X2.anchorPos1858._proof_1", "RectangularH3.X2.anchorPos1858"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameMarkerMassStripe1352.olean" ["RectangularH3.X2.massStripeW1352"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameStripePhysicalFlags1352.olean" ["RectangularH3.X2.mass_stripe_primary_independent1352._simp_1_1", "RectangularH3.X2.mass_stripe_primary_independent1352"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameMarkerMassStripe1352.olean" ["RectangularH3.X2.massStripeW1352.eq_1"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MassStripeTransverse1352.olean" ["RectangularH3.X2.mass_stripe_transverse1352._simp_1_1", "RectangularH3.X2.mass_stripe_transverse1352"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CommonOutgoing77_0330.olean" ["RectangularH3.X2.select_outgoing_kernel_77_0245._proof_1_1", "RectangularH3.X2.select_outgoing_kernel_77_0245._proof_1_2", "RectangularH3.X2.select_outgoing_kernel_77_0245._proof_1_3", "RectangularH3.X2.select_outgoing_kernel_77_0245._proof_1_4", "RectangularH3.X2.select_outgoing_kernel_77_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameStripePhysicalFlags1352.olean" ["RectangularH3.X2.same_stripe_select_kernel_771352"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMassLabelsKernel1949.olean" ["RectangularH3.X2.actual_mass_labels_kernel1949"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortPrimary772113.olean" ["RectangularH3.X2.actual_short_primary_77_2113._proof_1_1"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OntoRefinement0245.olean" ["RectangularH3.X2.fixed_owner_frame_lift_0245._proof_1_1", "RectangularH3.X2.onto_factor_same_target_0245._abel_1_2", "RectangularH3.X2.onto_factor_same_target_0245._abel_1_3", "RectangularH3.X2.onto_factor_same_target_0245._proof_1_1", "RectangularH3.X2.onto_factor_same_target_0245", "RectangularH3.X2.fixed_owner_frame_lift_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameYOwnerIntersection0245.olean" ["_private.X2SameYOwnerIntersection0245.0.RectangularH3.X2.fixed_owner_choose_one_incidence_0245._proof_1_1", "_private.X2SameYOwnerIntersection0245.0.RectangularH3.X2.literal_pullback_incidence_0245", "_private.X2SameYOwnerIntersection0245.0.RectangularH3.X2.fixed_owner_choose_one_incidence_0245", "RectangularH3.X2.same_actual_Y_and_owner_intersections_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SelectOutgoingKernelGNext2033.olean" ["RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_1", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_2", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_3", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_4", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_5", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_6", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_7", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033._proof_1_8", "RectangularH3.X2.select_outgoing_kernel_77_gnext2033"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadOntoAllBranches0330.olean" ["RectangularH3.X2.literalYTable0330._proof_1", "RectangularH3.X2.literalYTable0330._proof_2", "RectangularH3.X2.literalYTable0330", "RectangularH3.X2.literal_Y_reads_original_label_0330"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalCoreRank0134.olean" ["RectangularH3.X2.actual_receiver_tmul_0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadOntoAllBranches0330.olean" ["RectangularH3.X2.primaryLoc0330.match_1", "RectangularH3.X2.primaryLoc0330", "_private.X2LiteralLeadOntoAllBranches0330.0.RectangularH3.X2.primary_second_diff_0330", "RectangularH3.X2.primarySecond0330", "RectangularH3.X2.literal_primary_factors_0330"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OntoRefinement0245.olean" ["RectangularH3.X2.surjective_refinement_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadOntoAllBranches0330.olean" ["RectangularH3.X2.lift_literal_leading_onto_0330"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PrimaryPhysicalOwner0857.olean" ["RectangularH3.X2.primary_physical_owner0857"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortRetained0245.olean" ["RectangularH3.X2.primaryEval0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalThird0245.olean" ["RectangularH3.X2.choose_short_physical_third_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortRetained0245.olean" ["RectangularH3.X2.fullPrimary0245.match_1", "RectangularH3.X2.fullPrimary0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FullFreeColumnRank0134.olean" ["RectangularH3.X1.freeThirdColumn_apply0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CoreLocatedStripes0134.olean" ["_private.X2CoreLocatedStripes0134.0.RectangularH3.X2.coeffs_of_independent_0134", "RectangularH3.X2.independent_labeled_stripes_0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MassShear0203.olean" ["RectangularH3.X2.mass_shear_pair_independent_0203.match_1", "RectangularH3.X2.mass_shear_pair_independent_0203"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LeadingShort0203.olean" ["_private.X2LeadingShort0203.0.RectangularH3.X2.row_independent_of_mass_readback_0203.match_1", "_private.X2LeadingShort0203.0.RectangularH3.X2.row_independent_of_mass_readback_0203", "_private.X2LeadingShort0203.0.RectangularH3.X2.mass_readout_rows_0203", "RectangularH3.X2.leading_short_bank_witness_0203"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortWitness0203.olean" ["RectangularH3.X2.literal_short_leading_projected_rank_0203.match_1"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralLeadingCoefficient0203.olean" ["RectangularH3.X2.primaryShortDiag0203", "RectangularH3.X2.short_divided_difference_0203", "RectangularH3.X2.short_weighted_sum_shear_0203", "RectangularH3.X2.primary_difference_eq_free_shear_0203"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortWitness0203.olean" ["RectangularH3.X2.literal_short_leading_projected_rank_0203"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortRetained0245.olean" ["RectangularH3.X2.literal_short_retained_projected_rank_0245.match_1_1", "_private.X2ShortRetained0245.0.RectangularH3.X2.retainedPrimaryPosition0245.match_1", "_private.X2ShortRetained0245.0.RectangularH3.X2.retainedPrimaryPosition0245", "_private.X2ShortRetained0245.0.RectangularH3.X2.retained_primary_inj_0245", "RectangularH3.X2.retainedPrimaryMark0245._proof_1", "RectangularH3.X2.retainedPrimaryMark0245", "RectangularH3.X2.primary_column_restrict_0245", "RectangularH3.X2.literal_short_retained_projected_rank_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameSelectedShortThird0453.olean" ["RectangularH3.X2.selected_short_physical_third0453._proof_1_1", "RectangularH3.X2.selected_short_physical_third0453._proof_1_2", "RectangularH3.X2.selected_short_physical_third0453"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortOnOriginalOwner0857.olean" ["RectangularH3.X2.short_on_original_owner0857"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortPrimary772113.olean" ["RectangularH3.X2.actual_short_primary_77_2113"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalBuild0450.olean" ["RectangularH3.X2.x2_build_marked_short_physical0450._proof_1_1", "RectangularH3.X2.x2_build_marked_short_physical0450._proof_1_2"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SamePairCotypeTop1444.olean" ["RectangularH3.X2.same_owner_cotype_top_of_exact_dim1444._proof_1_1", "RectangularH3.X2.same_owner_cotype_top_of_exact_dim1444"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ConcreteOutNext2033.olean" ["RectangularH3.X2.x2_concrete_out_next2033._proof_1_1"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FixedOutgoingReceiver2033.olean" ["RectangularH3.X2.x2_fixed_outgoing_receiver2033._proof_1_1", "RectangularH3.X2.x2_fixed_outgoing_receiver2033._proof_1_2", "RectangularH3.X2.x2_fixed_outgoing_receiver2033._proof_1_3", "RectangularH3.X2.x2_fixed_outgoing_receiver2033._proof_1_4", "RectangularH3.X2.x2_fixed_outgoing_receiver2033._proof_1_5", "RectangularH3.X2.x2_fixed_outgoing_receiver2033"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ConcreteOutNext2033.olean" ["RectangularH3.X2.x2_concrete_out_next2033"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedShortTops0411.olean" ["RectangularH3.X2.x2_marked_short_tops0411._proof_1_1", "RectangularH3.X2.x2_marked_short_tops0411._proof_1_2", "RectangularH3.X2.x2_marked_short_tops0411._proof_1_3", "RectangularH3.X2.x2_marked_short_tops0411._proof_1_4", "RectangularH3.X2.x2_marked_short_tops0411"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessWave2253.olean" ["RectangularH3.X2.x2_starless_wave_independent2253"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalComplete0450.olean" ["RectangularH3.X2.x2_complete_marked_short_physical0450"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CoreLocatedStripes0134.olean" ["RectangularH3.X2.leading_and_secondary_core_independent_0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalCoreRank0134.olean" ["RectangularH3.X2.actual_core_78_rank_0134"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalLeadingConsumption0203.olean" ["RectangularH3.X2.actual_core_78_rank_of_third_projection_0203"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralShortH00245.olean" ["RectangularH3.X2.secondaryOption0245.match_1", "RectangularH3.X2.secondaryOption0245", "RectangularH3.X2.secondarySecond0245.match_1", "RectangularH3.X2.secondarySecond0245", "RectangularH3.X2.secondaryStripeEquiv0245.match_1", "RectangularH3.X2.secondaryStripeEquiv0245.match_3", "RectangularH3.X2.secondaryStripeEquiv0245._proof_1", "RectangularH3.X2.secondaryStripeEquiv0245._proof_2", "RectangularH3.X2.secondaryStripeEquiv0245", "RectangularH3.X2.secondaryThird0245", "RectangularH3.X2.secondary_stripe_readback_0245", "RectangularH3.X2.literal_H0_rank_of_physical_stripes_0245"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OwnerWave0453.olean" ["RectangularH3.X2.secondary_wave_read_original0453"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedMassSecondary0338.olean" ["RectangularH3.X2.x2_marked_mass_secondary0338._proof_1_1", "RectangularH3.X2.x2_marked_mass_secondary0338._proof_1_2"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExceptionalBasicImage1140.olean" ["RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_1", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_2", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_3", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_4", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_5", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_6", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_7", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_8", "RectangularH3.X2.x2_exceptional_basic_image1140._proof_1_9", "RectangularH3.X2.x2_exceptional_basic_image1140"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExceptionalOwnerExact1140.olean" ["RectangularH3.X2.x2_exceptional_owner_exact1140._abel_1_1", "RectangularH3.X2.x2_exceptional_owner_exact1140"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedExtendedFrame0338.olean" ["RectangularH3.X2.x2_marked_extended_frame0338._proof_1_3", "RectangularH3.X2.x2_marked_extended_frame0338._proof_1_4", "RectangularH3.X2.x2_marked_extended_frame0338._proof_1_5", "RectangularH3.X2.x2_marked_extended_frame0338._proof_1_6", "RectangularH3.X2.x2_marked_extended_frame0338._proof_1_7", "RectangularH3.X2.x2_marked_extended_frame0338._proof_1_8", "RectangularH3.X2.x2_marked_extended_frame0338.match_1_1", "RectangularH3.X2.x2_marked_extended_frame0338"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedSecondaryPhysical0338.olean" ["RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_1", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_2", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_3", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_4", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_5", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_6", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_7", "RectangularH3.X2.x2_plain_marked_secondary_physical0338._proof_1_8", "_private.X2MarkedSecondaryPhysical0338.0.RectangularH3.X2.extra_disjoint0338", "_private.X2MarkedSecondaryPhysical0338.0.RectangularH3.X2.stripe_map0338", "RectangularH3.X2.x2_plain_marked_secondary_physical0338"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedMassSecondary0338.olean" ["RectangularH3.X2.x2_marked_mass_secondary0338"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedSecondaryH00338.olean" ["RectangularH3.X2.x2_plain_marked_geometric_H00338"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalBuild0450.olean" ["RectangularH3.X2.x2_build_marked_short_physical0450"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedBudgetBuild0450.olean" ["RectangularH3.X2.x2_marked_short_record_from_budget0450._proof_1_1", "RectangularH3.X2.x2_marked_short_record_from_budget0450"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalMarkedPhysical0534.olean" ["RectangularH3.X2.x2_original_marked_physical0534"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalMarkedLedger0534.olean" ["_private.X2OriginalMarkedLedger0534.0.RectangularH3.X2.native_cards_literal0534._proof_1_1", "_private.X2OriginalMarkedLedger0534.0.RectangularH3.X2.native_cards_literal0534", "_private.X2OriginalMarkedLedger0534.0.RectangularH3.X2.native_receiver_card_literal0534._proof_1_1", "_private.X2OriginalMarkedLedger0534.0.RectangularH3.X2.native_receiver_card_literal0534", "RectangularH3.X2.x2_original_native_dims0450", "RectangularH3.X2.x2_marked_short_original_input0534"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedOriginalRosterCounts0534.olean" ["RectangularH3.X2.x2_marked_x1_numeric_budget0534._proof_1_1", "RectangularH3.X2.x2_marked_x1_numeric_budget0534._proof_1_2", "RectangularH3.X2.x2_marked_x1_numeric_budget0534"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/EarlyBalancedOwners100.olean" ["RectangularH3.EarlyTransport46.balanced_owner_total100"]
run_cmd x2ReplayMixed041059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalExtraRoster0615.olean" ["RectangularH3.X2.x2_original_extra_roster_capacity0615._proof_1_1", "RectangularH3.X2.x2_original_extra_roster_capacity0615._proof_1_2", "RectangularH3.X2.x2_original_extra_roster_capacity0615._proof_1_4", "RectangularH3.X2.x2_original_extra_roster_capacity0615._proof_1_5", "RectangularH3.X2.x2_original_extra_roster_capacity0615._simp_1_3"]
#print axioms RectangularH3.EarlyTransport46.balanced_owner_total100
