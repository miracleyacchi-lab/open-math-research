import CyclicTensorHead2320
import Mathlib.Algebra.Polynomial.FieldDivision
import ThirdOfficialAfterRestored387Ends
import X2ActualMarkedShortBudget0450
import X2CotypeOwnerAssignment1444
import X2MarkedPhysicalRecord0450
import X2ShortFullMenu0711
import Lean.Elab.Command
import Lean.AddDecl
import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-common-1352/CoordR3/X2CotypeCoordinateWitness1352.olean"⟩
  let selected : List String := ["RectangularH3.X2.cotypeCoordinateFrame1352", "RectangularH3.X2.cotypeCoordinateFrame1352.eq_1", "RectangularH3.X2.cotype_coordinate_injective1352", "RectangularH3.X2.cotype_three_coordinate_witness1352", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_1", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_10", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_11", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_12", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_13", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_14", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_15", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_16", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_17", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_18", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_19", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_2", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_20", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_21", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_3", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_4", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_5", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_6", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_7", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_8", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_9", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.coordinate_frame_avoids1352", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_1", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_2", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_3", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_4", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_5", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_6", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_7", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352._proof_1_1", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352._proof_1_2"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
        let dec : Declaration ← match c with
          | .thmInfo info => pure (.thmDecl info)
          | .defnInfo info =>
            if info.safety == .safe then pure (.defnDecl info)
            else throwError "non-safe definition {c.name}"
          | .opaqueInfo info =>
            if !info.isUnsafe then pure (.opaqueDecl info)
            else throwError "non-safe opaque {c.name}"
          | _ => throwError "unsupported declaration {c.name}; no axioms"
        liftCoreM <| Lean.addDecl dec
        let some checked := (← getEnv).find? c.name
          | throwError "kernel did not register {c.name}"
        unless checked.type == c.type && checked.levelParams == c.levelParams &&
            checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throwError "kernel declaration differs {c.name}"
        match c, checked with
        | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
        | _, _ => throwError "kernel kind differs {c.name}"
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg



run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-common-1352/PairR2/X2CotypePairWitness1352.olean"⟩
  let selected : List String := ["RectangularH3.X2.cotype_pair_coordinate_witness1352", "RectangularH3.X2.cotype_pair_coordinate_witness1352._proof_1_1", "RectangularH3.X2.cotype_pair_coordinate_witness1352._proof_1_2", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.coordinate_basis_range1352", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_1", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_2", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_3", "_private.X2CotypePairWitness1352.0.RectangularH3.X2.endCoordinates1352._proof_4"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
        let dec : Declaration ← match c with
          | .thmInfo info => pure (.thmDecl info)
          | .defnInfo info =>
            if info.safety == .safe then pure (.defnDecl info)
            else throwError "non-safe definition {c.name}"
          | .opaqueInfo info =>
            if !info.isUnsafe then pure (.opaqueDecl info)
            else throwError "non-safe opaque {c.name}"
          | _ => throwError "unsupported declaration {c.name}; no axioms"
        liftCoreM <| Lean.addDecl dec
        let some checked := (← getEnv).find? c.name
          | throwError "kernel did not register {c.name}"
        unless checked.type == c.type && checked.levelParams == c.levelParams &&
            checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throwError "kernel declaration differs {c.name}"
        match c, checked with
        | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
        | _, _ => throwError "kernel kind differs {c.name}"
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg




#print axioms RectangularH3.X2.cotype_pair_coordinate_witness1352
