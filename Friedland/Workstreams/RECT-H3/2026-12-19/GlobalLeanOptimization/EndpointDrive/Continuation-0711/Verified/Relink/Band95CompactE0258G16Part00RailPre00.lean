import Band95CompactE0258G15
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded88To90Mark6To92320.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.S88T6.Idx", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.S88T6.qTape", "RectangularH3.BandCoordinate.Mixed1522.S88T6.target", "RectangularH3.BandCoordinate.Mixed1522.S88T6.uTape", "RectangularH3.BandCoordinate.Mixed1522.S88T6.vTape", "RectangularH3.BandCoordinate.Mixed1522.S88T6.β", "RectangularH3.BandCoordinate.Mixed1522.S88T6.coordinate", "RectangularH3.BandCoordinate.Mixed1522.S88T6.leftRow", "RectangularH3.BandCoordinate.Mixed1522.S88T6.quotient", "RectangularH3.BandCoordinate.Mixed1522.S88T6.vWeight", "RectangularH3.BandCoordinate.Mixed1522.S88T6.aNat", "RectangularH3.BandCoordinate.Mixed1522.S88T6.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T6.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S88T6.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T6.aCast", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.S88T6.vCast", "RectangularH3.BandCoordinate.Mixed1522.S88T6.packedD0", "RectangularH3.BandCoordinate.Mixed1522.S88T6.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded88To90Mark6To92320Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row88_marks6to9_2320._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row88_marks6to9_2320"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded88To90Mark9To122320.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.S88T9.Idx", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.S88T9.qTape", "RectangularH3.BandCoordinate.Mixed1522.S88T9.target", "RectangularH3.BandCoordinate.Mixed1522.S88T9.uTape", "RectangularH3.BandCoordinate.Mixed1522.S88T9.vTape", "RectangularH3.BandCoordinate.Mixed1522.S88T9.β", "RectangularH3.BandCoordinate.Mixed1522.S88T9.coordinate", "RectangularH3.BandCoordinate.Mixed1522.S88T9.leftRow", "RectangularH3.BandCoordinate.Mixed1522.S88T9.quotient", "RectangularH3.BandCoordinate.Mixed1522.S88T9.vWeight", "RectangularH3.BandCoordinate.Mixed1522.S88T9.aNat", "RectangularH3.BandCoordinate.Mixed1522.S88T9.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T9.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S88T9.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T9.aCast", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.S88T9.vCast", "RectangularH3.BandCoordinate.Mixed1522.S88T9.packedD0", "RectangularH3.BandCoordinate.Mixed1522.S88T9.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded88To90Mark9To122320Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row88_marks9to12_2320._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row88_marks9to12_2320"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandRows88To901703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.liftRow", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft0._proof_1_1", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft1._proof_1_1", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft2._proof_1_1", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft0", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft1", "_private.BandRows88To901703.0.RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.sameLeft2", "RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.all_rows"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.Rows88v1703.liftRow
