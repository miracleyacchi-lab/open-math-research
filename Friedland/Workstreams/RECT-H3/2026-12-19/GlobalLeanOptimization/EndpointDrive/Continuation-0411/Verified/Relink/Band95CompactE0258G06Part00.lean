import Band95CompactE0258G06Part00Split00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileRead01552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.read0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.TrueTile.read0"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileRead11552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.read1._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.TrueTile.read1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileRead21552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.read2._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.TrueTile.read2"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileRead31552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.read3._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.TrueTile.read3"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileRead41552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.read4._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.TrueTile.read4"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandTrueTileActual1552.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.TrueTile.actual_BAND_left_inverse_tile1552"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandRows4To61703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.bRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.bRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.bRow", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.liftRow", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeft._proof_1_1", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeftB._proof_1_1", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeftFirst._proof_1_1", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeft", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeftB", "_private.BandRows4To61703.0.RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.sameLeftFirst", "RectangularH3.BandCoordinate.Mixed1522.Rows4v1703.all_rows"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded6To8Mark0To11624.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N6T0.Idx", "RectangularH3.BandCoordinate.Mixed1522.N6T0.keepCol._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N6T0.keepCol._proof_2", "RectangularH3.BandCoordinate.Mixed1522.N6T0.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N6T0.qTape", "RectangularH3.BandCoordinate.Mixed1522.N6T0.target", "RectangularH3.BandCoordinate.Mixed1522.N6T0.uTape", "RectangularH3.BandCoordinate.Mixed1522.N6T0.vTape", "RectangularH3.BandCoordinate.Mixed1522.N6T0.β", "RectangularH3.BandCoordinate.Mixed1522.N6T0.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N6T0.keepCol._proof_3", "RectangularH3.BandCoordinate.Mixed1522.N6T0.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N6T0.quotient", "RectangularH3.BandCoordinate.Mixed1522.N6T0.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N6T0.aNat", "RectangularH3.BandCoordinate.Mixed1522.N6T0.keepCol", "RectangularH3.BandCoordinate.Mixed1522.N6T0.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T0.aCast", "RectangularH3.BandCoordinate.Mixed1522.N6T0.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T0.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N6T0.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N6T0.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N6T0.vCast", "RectangularH3.BandCoordinate.Mixed1522.N6T0.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N6T0.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded6To8Mark0To11624Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row6_marks0to1_1624._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row6_marks0to1_1624"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.band_inverse_row6_marks0to1_1624
