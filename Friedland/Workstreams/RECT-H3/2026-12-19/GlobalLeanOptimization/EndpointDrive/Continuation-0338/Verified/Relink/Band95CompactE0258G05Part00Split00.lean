import Band95CompactE0258G04
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded58To60Mark0To31920.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N58T0.Idx", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N58T0.qTape", "RectangularH3.BandCoordinate.Mixed1522.N58T0.target", "RectangularH3.BandCoordinate.Mixed1522.N58T0.uTape", "RectangularH3.BandCoordinate.Mixed1522.N58T0.vTape", "RectangularH3.BandCoordinate.Mixed1522.N58T0.β", "RectangularH3.BandCoordinate.Mixed1522.N58T0.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N58T0.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N58T0.quotient", "RectangularH3.BandCoordinate.Mixed1522.N58T0.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N58T0.aNat", "RectangularH3.BandCoordinate.Mixed1522.N58T0.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T0.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N58T0.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T0.aCast", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N58T0.vCast", "RectangularH3.BandCoordinate.Mixed1522.N58T0.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N58T0.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded58To60Mark0To31920Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row58_marks0to3_1920._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row58_marks0to3_1920"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded58To60Mark3To61920.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N58T3.Idx", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N58T3.qTape", "RectangularH3.BandCoordinate.Mixed1522.N58T3.target", "RectangularH3.BandCoordinate.Mixed1522.N58T3.uTape", "RectangularH3.BandCoordinate.Mixed1522.N58T3.vTape", "RectangularH3.BandCoordinate.Mixed1522.N58T3.β", "RectangularH3.BandCoordinate.Mixed1522.N58T3.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N58T3.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N58T3.quotient", "RectangularH3.BandCoordinate.Mixed1522.N58T3.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N58T3.aNat", "RectangularH3.BandCoordinate.Mixed1522.N58T3.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T3.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N58T3.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T3.aCast", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N58T3.vCast", "RectangularH3.BandCoordinate.Mixed1522.N58T3.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N58T3.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded58To60Mark3To61920Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row58_marks3to6_1920._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row58_marks3to6_1920"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandLowerRows58To601920.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.liftRow", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_6", "_private.BandLowerRows58To601920.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.sameLeftFirst._proof_1_1", "_private.BandLowerRows58To601920.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.sameLeftSecond._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows._proof_1_5", "_private.BandLowerRows58To601920.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.sameLeftFirst", "_private.BandLowerRows58To601920.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.sameLeftSecond", "RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.all_rows"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.LowerRows58v1920.liftRow
