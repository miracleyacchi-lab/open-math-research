import Band95CompactE0258G03
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandLowerRows44To461828.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.liftRow", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.all_rows._proof_1_3", "_private.BandLowerRows44To461828.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.sameLeftFirst._proof_1_1", "_private.BandLowerRows44To461828.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.sameLeftFirst", "RectangularH3.BandCoordinate.Mixed1522.LowerRows44v1828.all_rows"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded46To48Mark0To31854.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N46T0.Idx", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N46T0.qTape", "RectangularH3.BandCoordinate.Mixed1522.N46T0.target", "RectangularH3.BandCoordinate.Mixed1522.N46T0.uTape", "RectangularH3.BandCoordinate.Mixed1522.N46T0.vTape", "RectangularH3.BandCoordinate.Mixed1522.N46T0.β", "RectangularH3.BandCoordinate.Mixed1522.N46T0.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N46T0.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N46T0.quotient", "RectangularH3.BandCoordinate.Mixed1522.N46T0.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N46T0.aNat", "RectangularH3.BandCoordinate.Mixed1522.N46T0.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T0.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N46T0.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T0.aCast", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N46T0.vCast", "RectangularH3.BandCoordinate.Mixed1522.N46T0.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N46T0.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded46To48Mark0To31854Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row46_marks0to3_1854._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row46_marks0to3_1854"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded46To48Mark3To61854.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N46T3.Idx", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N46T3.qTape", "RectangularH3.BandCoordinate.Mixed1522.N46T3.target", "RectangularH3.BandCoordinate.Mixed1522.N46T3.uTape", "RectangularH3.BandCoordinate.Mixed1522.N46T3.vTape", "RectangularH3.BandCoordinate.Mixed1522.N46T3.β", "RectangularH3.BandCoordinate.Mixed1522.N46T3.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N46T3.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N46T3.quotient", "RectangularH3.BandCoordinate.Mixed1522.N46T3.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N46T3.aNat", "RectangularH3.BandCoordinate.Mixed1522.N46T3.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T3.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N46T3.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T3.aCast", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N46T3.vCast", "RectangularH3.BandCoordinate.Mixed1522.N46T3.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N46T3.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded46To48Mark3To61854Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row46_marks3to6_1854._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row46_marks3to6_1854"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandLowerRows46To481854.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.liftRow", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_6", "_private.BandLowerRows46To481854.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.sameLeftFirst._proof_1_1", "_private.BandLowerRows46To481854.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.sameLeftSecond._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows._proof_1_5", "_private.BandLowerRows46To481854.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.sameLeftFirst", "_private.BandLowerRows46To481854.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.sameLeftSecond", "RectangularH3.BandCoordinate.Mixed1522.LowerRows46v1854.all_rows"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded48To50Mark0To61703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N48T0.Idx", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N48T0.qTape", "RectangularH3.BandCoordinate.Mixed1522.N48T0.target", "RectangularH3.BandCoordinate.Mixed1522.N48T0.uTape", "RectangularH3.BandCoordinate.Mixed1522.N48T0.vTape", "RectangularH3.BandCoordinate.Mixed1522.N48T0.β", "RectangularH3.BandCoordinate.Mixed1522.N48T0.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N48T0.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N48T0.quotient", "RectangularH3.BandCoordinate.Mixed1522.N48T0.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N48T0.aNat", "RectangularH3.BandCoordinate.Mixed1522.N48T0.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N48T0.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N48T0.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N48T0.aCast", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_11", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_12", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.N48T0.vCast", "RectangularH3.BandCoordinate.Mixed1522.N48T0.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N48T0.folded_matches_target1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded48To50Mark0To61703Entry.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.band_inverse_row48_marks0to6_1703._proof_1", "RectangularH3.BandCoordinate.Mixed1522.band_inverse_row48_marks0to6_1703"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandLowerRows48To501828.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.liftRow", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.all_rows._proof_1_3", "_private.BandLowerRows48To501828.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.sameLeftFirst._proof_1_1", "_private.BandLowerRows48To501828.0.RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.sameLeftFirst", "RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.all_rows"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.LowerRows48v1828.liftRow
