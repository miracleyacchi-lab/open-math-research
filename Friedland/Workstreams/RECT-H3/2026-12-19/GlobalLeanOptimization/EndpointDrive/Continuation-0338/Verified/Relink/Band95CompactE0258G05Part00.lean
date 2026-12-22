import Band95CompactE0258G05Part00Split00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded0To1Mark2To121552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.R0T2.Idx", "RectangularH3.BandCoordinate.Mixed1522.R0T2.qTape", "RectangularH3.BandCoordinate.Mixed1522.R0T2.target", "RectangularH3.BandCoordinate.Mixed1522.R0T2.uTape", "RectangularH3.BandCoordinate.Mixed1522.R0T2.vTape", "RectangularH3.BandCoordinate.Mixed1522.R0T2.β", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1", "RectangularH3.BandCoordinate.Mixed1522.R0T2.coordinate", "RectangularH3.BandCoordinate.Mixed1522.R0T2.leftRow", "RectangularH3.BandCoordinate.Mixed1522.R0T2.quotient", "RectangularH3.BandCoordinate.Mixed1522.R0T2.vWeight", "RectangularH3.BandCoordinate.Mixed1522.R0T2.aNat", "RectangularH3.BandCoordinate.Mixed1522.R0T2.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.R0T2.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.R0T2.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.R0T2.aCast", "RectangularH3.BandCoordinate.Mixed1522.R0T2.vCast", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_1", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_10", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_2", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_3", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_4", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_5", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_6", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_7", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_8", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point._proof_1_9", "_private.BandFolded0To1Mark2To121552.0.RectangularH3.BandCoordinate.Mixed1522.R0T2.packedD0Point", "RectangularH3.BandCoordinate.Mixed1522.R0T2.folded_matches_target1522"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded0To1Mark2To121552Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row0_marks2to12_1552._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row0_marks2to12_1552"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandMixedFoldedEntry1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_first_left_inverse_two_marks1522"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandInverseRowZero1552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_left_inverse_row_zero_full1552._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.band_left_inverse_row_zero_full1552._proof_1_3", "_private.BandInverseRowZero1552.0.RectangularH3.BandCoordinate.Mixed1522.sameLeft0", "RectangularH3.BandCoordinate.Mixed1522.band_left_inverse_row_zero_full1552._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.band_left_inverse_row_zero_full1552._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.band_left_inverse_row_zero_full1552"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandRows0To11624.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Rows0.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.Rows0.all_rows._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.Rows0.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows0.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows0.liftRow", "RectangularH3.BandCoordinate.Mixed1522.Rows0.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.Rows0.all_rows._proof_1_4", "_private.BandRows0To11624.0.RectangularH3.BandCoordinate.Mixed1522.Rows0.sameLeft._proof_1_1", "_private.BandRows0To11624.0.RectangularH3.BandCoordinate.Mixed1522.Rows0.sameLeft", "RectangularH3.BandCoordinate.Mixed1522.Rows0.all_rows"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded1To2Mark0To21552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.R1T0.Idx", "RectangularH3.BandCoordinate.Mixed1522.R1T0.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.R1T0.qTape", "RectangularH3.BandCoordinate.Mixed1522.R1T0.target", "RectangularH3.BandCoordinate.Mixed1522.R1T0.uTape", "RectangularH3.BandCoordinate.Mixed1522.R1T0.vTape", "RectangularH3.BandCoordinate.Mixed1522.R1T0.β", "RectangularH3.BandCoordinate.Mixed1522.R1T0.coordinate", "RectangularH3.BandCoordinate.Mixed1522.R1T0.leftRow", "RectangularH3.BandCoordinate.Mixed1522.R1T0.quotient", "RectangularH3.BandCoordinate.Mixed1522.R1T0.vWeight", "RectangularH3.BandCoordinate.Mixed1522.R1T0.aNat", "RectangularH3.BandCoordinate.Mixed1522.R1T0.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.R1T0.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.R1T0.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.R1T0.aCast", "RectangularH3.BandCoordinate.Mixed1522.R1T0.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.R1T0.vCast", "RectangularH3.BandCoordinate.Mixed1522.R1T0.packedD0", "RectangularH3.BandCoordinate.Mixed1522.R1T0.folded_matches_target1522"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded1To2Mark0To21552Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row1_marks0to2_1552._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row1_marks0to2_1552"]
  for name in selected do
    let some c := d.constants.find? (fun x => x.name.toString == name)
      | throwError "required constant {name} absent"
    let env ← getEnv
    if env.contains c.name then
      throwError "unexpected already imported declaration {c.name}"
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
  let _ := reg


#print axioms RectangularH3.BandCoordinate.Mixed1522.band_inverse_row1_marks0to2_1552
