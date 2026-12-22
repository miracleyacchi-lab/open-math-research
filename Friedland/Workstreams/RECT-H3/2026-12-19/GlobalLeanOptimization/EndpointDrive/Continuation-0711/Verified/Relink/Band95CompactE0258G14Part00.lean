import Band95CompactE0258G14Part00RailPre00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded76To78Mark0To32232Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks0to3_2232._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks0to3_2232"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded76To78Mark3To62232.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.S76T3.Idx", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.S76T3.qTape", "RectangularH3.BandCoordinate.Mixed1522.S76T3.target", "RectangularH3.BandCoordinate.Mixed1522.S76T3.uTape", "RectangularH3.BandCoordinate.Mixed1522.S76T3.vTape", "RectangularH3.BandCoordinate.Mixed1522.S76T3.β", "RectangularH3.BandCoordinate.Mixed1522.S76T3.coordinate", "RectangularH3.BandCoordinate.Mixed1522.S76T3.leftRow", "RectangularH3.BandCoordinate.Mixed1522.S76T3.quotient", "RectangularH3.BandCoordinate.Mixed1522.S76T3.vWeight", "RectangularH3.BandCoordinate.Mixed1522.S76T3.aNat", "RectangularH3.BandCoordinate.Mixed1522.S76T3.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S76T3.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S76T3.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S76T3.aCast", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.S76T3.vCast", "RectangularH3.BandCoordinate.Mixed1522.S76T3.packedD0", "RectangularH3.BandCoordinate.Mixed1522.S76T3.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded76To78Mark3To62232Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks3to6_2232._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks3to6_2232"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded76To78Mark6To121703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N76T6.Idx", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N76T6.qTape", "RectangularH3.BandCoordinate.Mixed1522.N76T6.target", "RectangularH3.BandCoordinate.Mixed1522.N76T6.uTape", "RectangularH3.BandCoordinate.Mixed1522.N76T6.vTape", "RectangularH3.BandCoordinate.Mixed1522.N76T6.β", "RectangularH3.BandCoordinate.Mixed1522.N76T6.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N76T6.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N76T6.quotient", "RectangularH3.BandCoordinate.Mixed1522.N76T6.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N76T6.aNat", "RectangularH3.BandCoordinate.Mixed1522.N76T6.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N76T6.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N76T6.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N76T6.aCast", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_11", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_12", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.N76T6.vCast", "RectangularH3.BandCoordinate.Mixed1522.N76T6.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N76T6.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded76To78Mark6To121703Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks6to12_1703._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks6to12_1703"]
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



#print axioms RectangularH3.BandCoordinate.Mixed1522.band_inverse_row76_marks6to12_1703
