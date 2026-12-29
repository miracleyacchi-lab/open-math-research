import Lean.Environment
open Lean

def roots : Array Name := #[`RectangularH3.Backwards107.YearEnd.U5OriginalPhysicalTwoPositiveSplitCountsDec26,`RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26,`RectangularH3.Backwards107.YearEnd.actualABEveryNativeThirdSeat1225,`RectangularH3.Backwards107.YearEnd.every_true_native_placed_receiver_gives_the_original_F121_polynomials_of_its_two_donors1225,`RectangularH3.Backwards107.YearEnd.nativeOriginalDonorBlockAtItsTrueGlobalReceiver1225,`RectangularH3.Backwards107.YearEnd.native_large_all_balanced_actual_local_tops_and_grid_u5u4_dec26_twoPositive,`RectangularH3.Backwards107.YearEnd.native_original_large_hall_row_is_free_from_six_spare,`RectangularH3.Backwards107.YearEnd.originalRankedBankWithTrueDonorNames1225,`RectangularH3.Backwards107.YearEnd.original_four_cyclic_fibres_all_read_their_true_raw_mark1225,`RectangularH3.Backwards107.YearEnd.tiny193_physical_original_arm_plan_fills_the_true_receiver1225_actualtwo_dec26_unwindowed_positive,`RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26,`RectangularH3.Backwards107.YearEnd.u5_both_actual_receiver_seats_from_true_half_offset_only_dec26,`RectangularH3.Packet.ActualCompleteRowLabel1225,`RectangularH3.Packet.ActualPacketEval1225,`RectangularH3.Packet.OriginalBlockRows1225,`RectangularH3.Packet.OriginalNamedReceiverBlock1225,`RectangularH3.Packet.RealOriginalBlockRecipe1225,`RectangularH3.Packet.TrueSourceLabel1225,`RectangularH3.Packet.actualEvaluationAnchor1225,`RectangularH3.Packet.actualPairOfOwnerFibres1225,`RectangularH3.Packet.actualPhysicalSupportOfPacketEval1225,`RectangularH3.Packet.all_unchosen_original_filler_coordinates_come_from_the_actual_reverse_mark_chart1225,`RectangularH3.Packet.each_reverse_donor_degree_has_its_precise_two_original_physical_dimensions1225,`RectangularH3.Packet.exactlyTheTrueOriginalTwoDonorRecipes1225,`RectangularH3.Packet.grid_of_mixed_packet_original_polynomial_receivers_parametric_dec25,`RectangularH3.Packet.one_original_nonzero_guard_pays_every_named_terminal_kernel_on_every_donor1225,`RectangularH3.Packet.originalAuthenticF121Bank1225,`RectangularH3.Packet.originalCompleteReceiverRows1225,`RectangularH3.Packet.originalComponentEmbed735,`RectangularH3.Packet.originalPolyOwnerF735,`RectangularH3.Packet.originalPolyOwnerW735,`RectangularH3.Packet.originalTerminalEarlierWithAnchor1225,`RectangularH3.Packet.original_component_box735,`RectangularH3.Packet.original_earlier_terminal_on_global_mark_chart_dec25,`RectangularH3.Packet.original_free_block_gives_terminal_kernel_and_earlier_zero_dec25,`RectangularH3.Packet.original_full_pivot_third_fibre_from_two_actual_owners_dec25,`RectangularH3.Packet.original_inverse_packet_slots_really_count_those_marks_only1225,`RectangularH3.Packet.original_kernel_prescribe_every_actual_selected_coordinate_dec25,`RectangularH3.Packet.original_main_selected_on_global_mark_chart_dec25,`RectangularH3.Packet.original_mixed_packet_full_pivot_dec25,`RectangularH3.Packet.original_mixed_packet_ordinary_front_dec25,`RectangularH3.Packet.original_placed_F121_receiver_has_an_authentic_polynomial_for_every_named_recipe1225,`RectangularH3.Packet.original_receiver_third_quotient_survives_all_outside_placements1225,`RectangularH3.Packet.original_reserved_packet_total_counts_real_marks_and_transfer_arms1225,`RectangularH3.Packet.original_reserved_packet_weight_bound_from_its_own_arms1225,`RectangularH3.Packet.original_reverse_initial_slots_are_the_true_two_and_three_step_donors1225,`RectangularH3.Packet.original_reverse_owner_order_has_its_actual_successor1225,`RectangularH3.Packet.original_reverse_owner_order_visits_each_other_physical_owner_exactly_once1225,`RectangularH3.Packet.original_strict_donor_slots_cover_exactly_the_unfixed_owners1225,`RectangularH3.Packet.original_terminal_residual_on_global_mark_chart_dec25,`RectangularH3.Packet.original_two_owner_middle_span_from_raw_spark_dec25,`RectangularH3.Packet.packetMarkWeight1225,`RectangularH3.Packet.physical_receiver_from_same_permutation_and_original_split1225,`RectangularH3.Packet.polynomialOfAllNamedActualBlocks1225,`RectangularH3.Packet.rawMarkedReceiverPolynomial1225,`RectangularH3.Packet.receiverReverseTag1225,`RectangularH3.Packet.recipeReadsItsActualLabels1225,`RectangularH3.Packet.selectedTerminalKeyAtRealRow1225,`RectangularH3.Packet.tinyFinNamedWholeOriginalRawReceiver1225,`RectangularH3.Packet.tiny_fin_named_raw_row_reads_the_actual_sum_label1225,`RectangularH3.Packet.tiny_raw_coordinate_embeds_on_original_axis_dec25,`RectangularH3.Packet.tiny_raw_terminal_embeds_on_original_axis_dec25,`RectangularH3.Packet.trueBlockRawPivotParams1225,`RectangularH3.Packet.trueBlockRawPivotsActuallyDisjoint1225,`RectangularH3.Packet.trueBlockRawPolynomial1225,`RectangularH3.Packet.trueBothDonorSiteSource1225,`RectangularH3.Packet.truePacketSlopeDec25,`RectangularH3.Packet.truePacketVelocityDec25,`RectangularH3.Packet.true_actual_packet_chart_local_slopes_dec25,`RectangularH3.Packet.true_main_packet_global_kernel_has_selected_later_support_dec25,`RectangularH3.PaperPencil.ActualSelectedTermAt1225,`RectangularH3.PaperPencil.PacketLabelsDec25,`RectangularH3.PaperPencil.TinyReceiverPacketSite1225,`RectangularH3.PaperPencil.actualABWholeAndBothSpecialsGoInsideOriginalTwoDonorBlocks1225,`RectangularH3.PaperPencil.actualSelectedMainCoordinatesWithTheTrueEvaluation1225,`RectangularH3.PaperPencil.actualSelectedMainOtherSource1225,`RectangularH3.PaperPencil.actualSelectedTerminalOriginalCoefficientLabels1225,`RectangularH3.PaperPencil.actualSingleSplitPerMarkArms1225,`RectangularH3.PaperPencil.actualSplitEvalEquiv1225,`RectangularH3.PaperPencil.actual_donor_two_per_mark_quotas_are_one_original_split1225,`RectangularH3.PaperPencil.actual_selected_physical_evals_fit_d1225,`RectangularH3.PaperPencil.actual_split_physical_evaluation_reads_exact_56_weights1225,`RectangularH3.PaperPencil.allPolynomialsOfNamedActualSourceAreInTheOneLimit1225,`RectangularH3.PaperPencil.chosenTerminalEvalPhysicalKey1225,`RectangularH3.PaperPencil.each_raw_coordinate_recipe_is_exactly_its_original_box1225,`RectangularH3.PaperPencil.exact_81_has_global_loose_bound,`RectangularH3.PaperPencil.native_true_cumulative_min_and_81_all,`RectangularH3.PaperPencil.originalTinyOwnerLabelToExactRawMark1225,`RectangularH3.PaperPencil.original_packet_placement_pays_every_row735,`RectangularH3.PaperPencil.original_rank_two_degree_le_offset79,`RectangularH3.PaperPencil.original_slot_coordinate_and_terminal_labels_still_read_the_same_actual_arms1225,`RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25,`RectangularH3.PaperPencil.reserveMarkTag1225,`RectangularH3.PaperPencil.sameRawOriginalKernelDataAt1225,`RectangularH3.PaperPencil.same_true_source_local_ranks_and_only_their_actual_transfers_give_the_root_GridSpan1225,`RectangularH3.PaperPencil.supervised_special_main_other_is_one_of_the_true_chosen_d1225,`RectangularH3.PaperPencil.the_one_true_native_donor_sends_all_polynomials_on_both_sides_to_the_real_recipient1225,`RectangularH3.PaperPencil.tinyLiteralOriginalLimitDec25,`RectangularH3.PaperPencil.tinyReceiverPacketActualArms1225,`RectangularH3.PaperPencil.tinyReceiverPacketSize1225,`RectangularH3.PaperPencil.tinyTerminalOriginalAtEvalDec25,`RectangularH3.PaperPencil.tiny_grouped_marks_equiv_dec25,`RectangularH3.PaperPencil.tiny_literal_one_global_exponent_dec25,`RectangularH3.PaperPencil.tiny_main_actual_receiver_label_dec25,`RectangularH3.PaperPencil.trueMainPacketChosenDec25,`RectangularH3.PaperPencil.true_main_chosen_ne_self_dec25,`RectangularH3.PaperPencil.true_main_receiver_coordinate_embedding_dec25,`RectangularH3.PaperPencil.true_ordinary_filler_recipe_at_any_receiver_consumes_its_single_actual_raw_row1225,`RectangularH3.PaperPencil.true_receiver_two_donors_realize_the_whole_physical_packet_port1225,`RectangularH3.PaperPencil.true_special_packet_exact_weight_destinations_dec25]
abbrev DB := Std.HashMap Name ConstantInfo
def getC (db : DB) (n : Name) : IO ConstantInfo := do
  let some ci := db[n]? | throw <| IO.userError s!"missing declaration {n}"
  if ci.isUnsafe then throw <| IO.userError s!"unsafe declaration {n}"
  return ci

def checkedAdd (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 1500000000 500000 d none (doCheck:=true) with
  | .ok e => return e
  | .error k =>
    let reason := match k with
      | .unknownConstant _ n => s!"unknown {n}"
      | .alreadyDeclared _ n => s!"duplicate {n}"
      | .other s => s
      | .deterministicTimeout => "timeout"
      | .deepRecursion => "recursion"
      | .exprTypeMismatch _ _ _ _ => "type mismatch"
      | .declTypeMismatch _ _ _ => "declaration type mismatch"
      | _ => "rejected"
    throw <| IO.userError s!"kernel: {d.getNames} {reason}"

partial def insertAll (db : DB) (env : Environment) (n : Name) (busy : NameSet := {}) : IO Environment := do
  if env.contains n then return env
  if busy.contains n then throw <| IO.userError s!"cycle {n}"
  let v ← getC db n
  let mut e := env
  let mut extra := v.getUsedConstantsAsSet
  for x in extra do
    if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler, `Lean.ofReduceNat].contains x then
      throw (IO.userError s!"unexpected dependency {x} in {n}")
  let mut ignoreNames : NameSet := {} 
  let next := busy.insert n
  let d ← match v with
    | .thmInfo v => pure <| Declaration.thmDecl v
    | .defnInfo v => pure <| Declaration.defnDecl v
    | .opaqueInfo v => pure <| Declaration.opaqueDecl v
    | .inductInfo v =>
      extra := {}
      let mut its : List InductiveType := []
      for j in v.all do
        let .inductInfo t ← getC db j | throw <| IO.userError "expected inductive"
        ignoreNames := ignoreNames.insert j
        for x in t.type.getUsedConstants do extra := extra.insert x
        let mut ct : List Constructor := []
        for k in t.ctors do
          let .ctorInfo f ← getC db k | throw <| IO.userError "expected constructor"
          for x in f.type.getUsedConstants do extra := extra.insert x
          ct := {name:=k, type:=f.type}::ct
        its := {name:=j,type:=t.type,ctors:=ct.reverse}::its
      pure <| Declaration.inductDecl v.levelParams v.numParams its.reverse false
    | .ctorInfo q =>
      let h ← insertAll db env q.induct next
      unless h.contains n do throw <| IO.userError s!"missing constructor {n}"
      return h
    | .recInfo q =>
      let some hd := q.all.head? | throw <| IO.userError "no recursor parent"
      let h ← insertAll db env hd next
      unless h.contains n do throw <| IO.userError s!"missing recursor {n}"
      return h
    | _ => throw <| IO.userError s!"cannot add {n}"
  for x in extra do
    if !ignoreNames.contains x && x != n then
      e ← insertAll db e x next
  if e.contains n then return e
  let h ← checkedAdd e d
  IO.println s!"verified {n}"
  return h

def baseMods : Array Name := #[`V24Degree, `Final668, `Mathlib.Data.Fin.Tuple.Sort, `Mathlib.RingTheory.Finiteness.Prod, `Mathlib.Analysis.Calculus.ContDiff.Operations,
    `Mathlib.Analysis.Calculus.ContDiff.RCLike, `Mathlib.Analysis.Calculus.Deriv.Inv,
    `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv,
    `Mathlib.Analysis.Complex.Polynomial.Basic, `Mathlib.Algebra.CharZero.Infinite,
    `Mathlib.LinearAlgebra.Dimension.Constructions, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas]

def main (args : List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let mut db : DB := {}
  for line in (← IO.FS.lines (args.headD "inputpaths")) do
    let [_,file] := line.splitOn "\t" | throw (IO.userError "bad path")
    let (m,_) ← readModuleData file
    for v in m.constants do db := db.insert v.name v
  IO.println s!"Loaded {db.size} declarations for selection"
  (← IO.getStdout).flush
  let core : Array Import := #[{module:=`V24Degree},{module:=`Final668}]
  let rest : Array Import := (baseMods.extract 2 baseMods.size).map fun n=>{module:=n}
  let e ← withImporting do
    let (_,st) ← (importModulesCore core .private).run default
    IO.println "Base passed"
    (← IO.getStdout).flush
    let (_,add) ← (importModulesCore rest .private).run st
    IO.println "Additional private math imports passed"
    (← IO.getStdout).flush
    finalizeImport add (core ++ rest) {} 0 true false .private (isModule:=false)
  IO.println s!"Base {e.header.moduleNames.size} modules"
  (← IO.getStdout).flush
  let extras : Array Name := #[`ContDiffAt.hasStrictFDerivAt,`ContDiff.mul,`HasDerivAt.mul_const,`HasDerivAt.fun_div,`HasDerivAt.congr_simp,`HasDerivAt.fun_sum,`PerfectSpace.not_isolated,`hasDerivAt_id',`CharZero.infinite,`HasFDerivAt.comp_hasDerivAt,`HasStrictFDerivAt.congr_of_eventuallyEq,`ContDiff.contDiffAt,`fderiv,`instPerfectSpace,`hasDerivAt_const_add_iff,`HasStrictFDerivAt.hasFDerivAt,`HasDerivAt.smul_const,`IsAlgClosed.instInfinite,`HasStrictFDerivAt,`HasDerivAt.const_mul,`ContDiff.add,`contDiffAt_pi,`contDiff_apply,`HasDerivAt.unique,`ContDiff,`hasFDerivAt_apply,`ContDiff.continuous,`contDiff_const,`Module.finrank_linearMap,`ContDiffAt,`HasFDerivAt.comp_hasDerivAt_of_eq,`HasDerivAt.congr_of_eventuallyEq,`ContDiffAt.div,`Module.Free.linearMap,`Module.Finite.linearMap,`HasDerivAt,`Complex.isAlgClosed,`HasDerivAt.const_sub,`HasFDerivAt,`HasStrictFDerivAt.map_nhds_eq_of_surj]
  for n in extras do
    unless e.contains n do IO.println s!"reference to check {n}"
  (← IO.getStdout).flush
  let mut env := e.setMainModule `Parents738
  for n in roots do
    env ← insertAll db env n
    IO.println s!"replayed root {n}"
    (← IO.getStdout).flush
  writeModule env "Parents738.olean" false
