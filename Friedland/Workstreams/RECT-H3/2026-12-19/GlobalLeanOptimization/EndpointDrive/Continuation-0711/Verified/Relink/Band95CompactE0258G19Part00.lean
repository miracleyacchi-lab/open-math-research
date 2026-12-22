import Band95CompactE0258G18
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandCoordinateGrid1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1458.instFactPrimeOfNatNat_bandCoordinateGrid1522._proof_1", "RectangularH3.BandCoordinate1458.mark1532", "_private.BandCoordinateGrid1522.0.RectangularH3.BandCoordinate1458.l_read1522", "RectangularH3.BandCoordinate1458.instFactPrimeOfNatNat_bandCoordinateGrid1522", "RectangularH3.BandCoordinate1458.markEmb1522._proof_1", "RectangularH3.BandCoordinate1458.markEmb1522", "_private.BandCoordinateGrid1522.0.RectangularH3.BandCoordinate1458.full_free1522", "RectangularH3.BandCoordinate1458.grid_13_13_95_of_coordinate_arms1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmRead1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.armRow", "RectangularH3.BandCoordinate1522.beta", "RectangularH3.BandCoordinate1522.nn_bound._proof_1_1", "_private.BandArmRead1522.0.RectangularH3.BandCoordinate1522.xbound._proof_1_1", "_private.BandArmRead1522.0.RectangularH3.BandCoordinate1522.ybound._proof_1_1", "RectangularH3.BandCoordinate1522.nn_bound", "RectangularH3.BandCoordinate1522.raw_fit._proof_1_1", "RectangularH3.BandCoordinate1522.wt", "_private.BandArmRead1522.0.RectangularH3.BandCoordinate1522.xbound", "_private.BandArmRead1522.0.RectangularH3.BandCoordinate1522.ybound", "RectangularH3.BandCoordinate1522.wt_bound", "RectangularH3.BandCoordinate1522.raw_fit"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNWords01522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.Tile0.data", "RectangularH3.BandCoordinate1522.Tile0.idx._proof_1", "RectangularH3.BandCoordinate1522.Tile0.idx._proof_2", "RectangularH3.BandCoordinate1522.Tile0.word", "RectangularH3.BandCoordinate1522.Tile0.idx", "RectangularH3.BandCoordinate1522.Tile0.read._proof_1_1", "RectangularH3.BandCoordinate1522.Tile0.read"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNWords171522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.Tile17.data", "RectangularH3.BandCoordinate1522.Tile17.idx._proof_1", "RectangularH3.BandCoordinate1522.Tile17.idx._proof_2", "RectangularH3.BandCoordinate1522.Tile17.word", "RectangularH3.BandCoordinate1522.Tile17.idx", "RectangularH3.BandCoordinate1522.Tile17.read._proof_1_1", "RectangularH3.BandCoordinate1522.Tile17.read"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNWords341522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.Tile34.data", "RectangularH3.BandCoordinate1522.Tile34.idx._proof_1", "RectangularH3.BandCoordinate1522.Tile34.idx._proof_2", "RectangularH3.BandCoordinate1522.Tile34.word", "RectangularH3.BandCoordinate1522.Tile34.idx", "RectangularH3.BandCoordinate1522.Tile34.read._proof_1_1", "RectangularH3.BandCoordinate1522.Tile34.read"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNWords1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.word._proof_1", "RectangularH3.BandCoordinate1522.word._proof_2", "RectangularH3.BandCoordinate1522.words_read._proof_1_2", "RectangularH3.BandCoordinate1522.words_read._proof_1_3", "RectangularH3.BandCoordinate1522.word._proof_3", "RectangularH3.BandCoordinate1522.word._proof_4", "RectangularH3.BandCoordinate1522.word", "RectangularH3.BandCoordinate1522.words_read"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmMark0Rows0to61522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0R0.row._proof_1", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.quoData", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.resData", "RectangularH3.BandCoordinate1522.M0R0.quo", "RectangularH3.BandCoordinate1522.M0R0.res", "RectangularH3.BandCoordinate1522.M0R0.row._proof_2", "RectangularH3.BandCoordinate1522.M0R0.exact_arm._proof_1_1", "RectangularH3.BandCoordinate1522.M0R0.row", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.res_fit._proof_1_1", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.packed._proof_1_1", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.res_fit", "_private.BandArmMark0Rows0to61522.0.RectangularH3.BandCoordinate1522.M0R0.packed", "RectangularH3.BandCoordinate1522.M0R0.exact_arm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmPhysicalRead1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.sparse_selected_row1522", "RectangularH3.BandCoordinate1522.sparse_selected_zero1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNormData01522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.ad", "RectangularH3.BandCoordinate1522.M0Norm.rd", "RectangularH3.BandCoordinate1522.M0Norm.ud", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.ip", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.p", "RectangularH3.BandCoordinate1522.M0Norm.aw", "RectangularH3.BandCoordinate1522.M0Norm.idx._proof_1", "RectangularH3.BandCoordinate1522.M0Norm.invIdx._proof_1", "RectangularH3.BandCoordinate1522.M0Norm.res", "RectangularH3.BandCoordinate1522.M0Norm.u", "RectangularH3.BandCoordinate1522.M0Norm.am", "RectangularH3.BandCoordinate1522.M0Norm.idx", "RectangularH3.BandCoordinate1522.M0Norm.invIdx", "RectangularH3.BandCoordinate1522.M0Norm.res_bound._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.am_bound._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.aw_read._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.res_bound", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.l._proof_1_1", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.r._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.am_bound", "RectangularH3.BandCoordinate1522.M0Norm.aw_read", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.l", "_private.BandArmNormData01522.0.RectangularH3.BandCoordinate1522.M0Norm.r", "RectangularH3.BandCoordinate1522.M0Norm.ce"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNorm0T01522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.T0.norm._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T0.row._proof_1", "_private.BandArmNorm0T01522.0.RectangularH3.BandCoordinate1522.M0Norm.T0.qd", "RectangularH3.BandCoordinate1522.M0Norm.T0.q", "RectangularH3.BandCoordinate1522.M0Norm.T0.row._proof_2", "RectangularH3.BandCoordinate1522.M0Norm.T0.row", "RectangularH3.BandCoordinate1522.M0Norm.T0.arm_part._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T0.norm._proof_1_2", "_private.BandArmNorm0T01522.0.RectangularH3.BandCoordinate1522.M0Norm.T0.checks._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T0.arm_part", "_private.BandArmNorm0T01522.0.RectangularH3.BandCoordinate1522.M0Norm.T0.checks", "RectangularH3.BandCoordinate1522.M0Norm.T0.norm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmMark0Rows12to181522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0R12.row._proof_1", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.quoData", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.resData", "RectangularH3.BandCoordinate1522.M0R12.quo", "RectangularH3.BandCoordinate1522.M0R12.res", "RectangularH3.BandCoordinate1522.M0R12.row._proof_2", "RectangularH3.BandCoordinate1522.M0R12.exact_arm._proof_1_1", "RectangularH3.BandCoordinate1522.M0R12.row", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.res_fit._proof_1_1", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.packed._proof_1_1", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.res_fit", "_private.BandArmMark0Rows12to181522.0.RectangularH3.BandCoordinate1522.M0R12.packed", "RectangularH3.BandCoordinate1522.M0R12.exact_arm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNorm0T121522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.T12.norm._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T12.row._proof_1", "_private.BandArmNorm0T121522.0.RectangularH3.BandCoordinate1522.M0Norm.T12.qd", "RectangularH3.BandCoordinate1522.M0Norm.T12.q", "RectangularH3.BandCoordinate1522.M0Norm.T12.row._proof_2", "RectangularH3.BandCoordinate1522.M0Norm.T12.row", "RectangularH3.BandCoordinate1522.M0Norm.T12.arm_part._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T12.norm._proof_1_2", "_private.BandArmNorm0T121522.0.RectangularH3.BandCoordinate1522.M0Norm.T12.checks._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T12.arm_part", "_private.BandArmNorm0T121522.0.RectangularH3.BandCoordinate1522.M0Norm.T12.checks", "RectangularH3.BandCoordinate1522.M0Norm.T12.norm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmMark0Rows18to241522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0R18.row._proof_1", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.quoData", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.resData", "RectangularH3.BandCoordinate1522.M0R18.quo", "RectangularH3.BandCoordinate1522.M0R18.res", "RectangularH3.BandCoordinate1522.M0R18.row._proof_2", "RectangularH3.BandCoordinate1522.M0R18.exact_arm._proof_1_1", "RectangularH3.BandCoordinate1522.M0R18.row", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.res_fit._proof_1_1", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.packed._proof_1_1", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.res_fit", "_private.BandArmMark0Rows18to241522.0.RectangularH3.BandCoordinate1522.M0R18.packed", "RectangularH3.BandCoordinate1522.M0R18.exact_arm"]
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


#print axioms RectangularH3.BandCoordinate1522.M0R18.row
