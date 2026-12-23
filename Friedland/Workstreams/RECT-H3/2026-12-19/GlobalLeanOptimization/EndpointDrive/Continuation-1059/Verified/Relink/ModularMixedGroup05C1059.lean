module
public import ModularMixedGroup05B1059
import all ModularMixedGroup05A1059
import all ModularMixedGroup05B1059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed05C1059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortBothStarlessH0AllG0933.olean" ["_private.X2ActualShortBothStarlessH0AllG0933.0.RectangularH3.X2.starless_lift_independent0853", "RectangularH3.X2.x2_actual_short_both_starless_H0_allg0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBothStarlessNativeActualPAllGGuard0933.olean" ["RectangularH3.X2.x2_actual_both_starless_native_actual_p_allg_guard0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessJFullOriginalAllIAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_1", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_10", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_11", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_2", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_3", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_4", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_5", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_6", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_7", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_8", "RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933._proof_1_9"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortStarlessJH0AllG0933.olean" ["RectangularH3.X2.x2_actual_short_starless_j_H0_allg0933._proof_1_1", "_private.X2ActualShortStarlessJH0AllG0933.0.RectangularH3.X2.any_g_target_card_budget0853._proof_1_1", "_private.X2ActualShortStarlessJH0AllG0933.0.RectangularH3.X2.any_g_target_card_budget0853", "RectangularH3.X2.x2_actual_short_starless_j_H0_allg0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessJNativeActualPAllGGuard0933.olean" ["RectangularH3.X2.x2_actual_starless_j_native_actual_p_allg_guard0933._proof_1_1", "RectangularH3.X2.x2_actual_starless_j_native_actual_p_allg_guard0933._proof_1_2", "RectangularH3.X2.x2_actual_starless_j_native_actual_p_allg_guard0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryAllRosterBudget0853.olean" ["RectangularH3.X2.x2_ordinary_all_roster_budget0853._proof_1_3", "RectangularH3.X2.x2_ordinary_all_roster_budget0853._simp_1_1", "RectangularH3.X2.x2_ordinary_all_roster_budget0853._simp_1_2", "RectangularH3.X2.x2_ordinary_all_roster_budget0853"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinarySelectedAugRank0853.olean" ["RectangularH3.X2.x2_ordinary_selected_aug_rank0853._proof_1_1", "RectangularH3.X2.x2_ordinary_selected_aug_rank0853"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessJOrdinaryBudget0853.olean" ["RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_1", "RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_2", "RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_3", "RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_4", "RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_5", "RectangularH3.X2.x2_starless_j_ordinary_budget0853._proof_1_6", "RectangularH3.X2.x2_starless_j_ordinary_budget0853"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedBanks0338.olean" ["RectangularH3.X2.x2_actual_bank_projection_det0338._abel_1_1", "RectangularH3.X2.x2_actual_bank_projection_det0338"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralThreeFixedBanks0338.olean" ["RectangularH3.X2.x2_literal_three_fixed_banks0338"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortReceiverFixedSplit0258.olean" ["RectangularH3.X2.x2_short_receiver_fixed_split0258._proof_1_1", "RectangularH3.X2.x2_short_receiver_fixed_split0258._proof_1_2", "RectangularH3.X2.x2_short_receiver_fixed_split0258"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessLiteralSelected0338.olean" ["RectangularH3.X2.x2_starless_literal_selected0338._proof_1_1"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedBanks0338.olean" ["RectangularH3.X2.x2_starless_selected_banks0338._proof_1_1"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedBasicFrame0258.olean" ["RectangularH3.X2.x2_starless_selected_basic_frame0258._proof_1_1", "RectangularH3.X2.x2_starless_selected_basic_frame0258._proof_1_2", "RectangularH3.X2.x2_starless_selected_basic_frame0258._proof_1_3", "RectangularH3.X2.x2_starless_selected_basic_frame0258"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedBanks0338.olean" ["_private.X2StarlessSelectedBanks0338.0.RectangularH3.X2.sup_range_ker_of_comp_surj0338._abel_1_1", "_private.X2StarlessSelectedBanks0338.0.RectangularH3.X2.sup_range_ker_of_comp_surj0338", "RectangularH3.X2.x2_starless_selected_banks0338"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessLiteralSelected0338.olean" ["RectangularH3.X2.x2_starless_literal_selected0338"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedBankData0933.olean" ["RectangularH3.X2.x2_starless_selected_bank_data0933._proof_1_1", "RectangularH3.X2.x2_starless_selected_bank_data0933._proof_1_2", "RectangularH3.X2.x2_starless_selected_bank_data0933._proof_1_3", "RectangularH3.X2.x2_starless_selected_bank_data0933._proof_1_4", "RectangularH3.X2.x2_starless_selected_bank_data0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedRawWitness0933.olean" ["RectangularH3.X2.x2_starless_selected_raw_witness0933._proof_1_1", "RectangularH3.X2.x2_starless_selected_raw_witness0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessSelectedRawOpen0933.olean" ["RectangularH3.X2.x2_starless_selected_raw_open0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessJFullOriginalAllIAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_j_full_original_alli_allg0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CommonMixedFullLedgerAtlas0933.olean" ["RectangularH3.X2.x2_common_mixed_full_ledger_atlas0933._proof_1_1"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalChartLabels0534.olean" ["RectangularH3.X2.x2_original_chart_labels0534._proof_1_1", "RectangularH3.X2.x2_original_chart_labels0534._proof_1_2", "RectangularH3.X2.x2_original_chart_labels0534._proof_1_3"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperOriginalLabels2159.olean" ["RectangularH3.X2.x2_paper_original_third_split2159._proof_1_1", "RectangularH3.X2.x2_paper_original_third_split2159._proof_1_2", "RectangularH3.X2.x2_paper_original_third_split2159"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalChartLabels0534.olean" ["RectangularH3.X2.x2_original_chart_labels0534"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CommonMixedFullLedgerAtlas0933.olean" ["RectangularH3.X2.x2_common_mixed_full_ledger_atlas0933"]
run_cmd x2ReplayMixed05C1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalShiftLayout0615.olean" ["RectangularH3.X2.x2_physical_shift_layout0615._proof_1_1", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_10", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_11", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_12", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_13", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_14", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_15", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_8", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_9", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_16", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_17", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_18", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_19", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_2", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_20", "RectangularH3.X2.x2_physical_shift_layout0615._proof_1_21"]
#print axioms RectangularH3.X2.x2_common_mixed_full_ledger_atlas0933
