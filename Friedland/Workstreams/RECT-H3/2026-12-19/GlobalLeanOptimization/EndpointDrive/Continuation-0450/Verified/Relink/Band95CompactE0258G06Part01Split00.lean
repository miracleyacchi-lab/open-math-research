import Band95CompactE0258G06Part00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded6To8Mark1To121624.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N6T1.Idx", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N6T1.qTape", "RectangularH3.BandCoordinate.Mixed1522.N6T1.target", "RectangularH3.BandCoordinate.Mixed1522.N6T1.uTape", "RectangularH3.BandCoordinate.Mixed1522.N6T1.vTape", "RectangularH3.BandCoordinate.Mixed1522.N6T1.β", "RectangularH3.BandCoordinate.Mixed1522.N6T1.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N6T1.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N6T1.quotient", "RectangularH3.BandCoordinate.Mixed1522.N6T1.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N6T1.aNat", "RectangularH3.BandCoordinate.Mixed1522.N6T1.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T1.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N6T1.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T1.aCast", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_11", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_12", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_13", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_14", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_15", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_16", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_17", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_18", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_19", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_20", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_21", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_22", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.N6T1.vCast", "RectangularH3.BandCoordinate.Mixed1522.N6T1.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N6T1.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded6To8Mark1To121624Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row6_marks1to12_1624._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row6_marks1to12_1624"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandRows6To81703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.bRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.bRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.bRow", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.liftRow", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeft._proof_1_1", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeftB._proof_1_1", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeftFirst._proof_1_1", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeft", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeftB", "_private.BandRows6To81703.0.RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.sameLeftFirst", "RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.all_rows"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.Rows6v1703.liftRow
