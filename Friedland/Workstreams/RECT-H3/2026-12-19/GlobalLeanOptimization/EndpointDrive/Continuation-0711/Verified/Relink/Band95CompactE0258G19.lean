import Band95CompactE0258G19Part00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNorm0T181522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.T18.norm._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T18.row._proof_1", "_private.BandArmNorm0T181522.0.RectangularH3.BandCoordinate1522.M0Norm.T18.qd", "RectangularH3.BandCoordinate1522.M0Norm.T18.q", "RectangularH3.BandCoordinate1522.M0Norm.T18.row._proof_2", "RectangularH3.BandCoordinate1522.M0Norm.T18.row", "RectangularH3.BandCoordinate1522.M0Norm.T18.arm_part._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T18.norm._proof_1_2", "_private.BandArmNorm0T181522.0.RectangularH3.BandCoordinate1522.M0Norm.T18.checks._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T18.arm_part", "_private.BandArmNorm0T181522.0.RectangularH3.BandCoordinate1522.M0Norm.T18.checks", "RectangularH3.BandCoordinate1522.M0Norm.T18.norm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmMark0Rows6to121522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0R6.row._proof_1", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.quoData", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.resData", "RectangularH3.BandCoordinate1522.M0R6.quo", "RectangularH3.BandCoordinate1522.M0R6.res", "RectangularH3.BandCoordinate1522.M0R6.row._proof_2", "RectangularH3.BandCoordinate1522.M0R6.exact_arm._proof_1_1", "RectangularH3.BandCoordinate1522.M0R6.row", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.res_fit._proof_1_1", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.packed._proof_1_1", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.res_fit", "_private.BandArmMark0Rows6to121522.0.RectangularH3.BandCoordinate1522.M0R6.packed", "RectangularH3.BandCoordinate1522.M0R6.exact_arm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNorm0T61522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.T6.norm._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T6.row._proof_1", "_private.BandArmNorm0T61522.0.RectangularH3.BandCoordinate1522.M0Norm.T6.qd", "RectangularH3.BandCoordinate1522.M0Norm.T6.q", "RectangularH3.BandCoordinate1522.M0Norm.T6.row._proof_2", "RectangularH3.BandCoordinate1522.M0Norm.T6.row", "RectangularH3.BandCoordinate1522.M0Norm.T6.arm_part._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T6.norm._proof_1_2", "_private.BandArmNorm0T61522.0.RectangularH3.BandCoordinate1522.M0Norm.T6.checks._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.T6.arm_part", "_private.BandArmNorm0T61522.0.RectangularH3.BandCoordinate1522.M0Norm.T6.checks", "RectangularH3.BandCoordinate1522.M0Norm.T6.norm"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNormMerge01522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_2", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_3", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_4", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_5", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_6", "RectangularH3.BandCoordinate1522.M0Norm.exact_all._proof_1_7", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_2", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_3", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_4", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_5", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_6", "RectangularH3.BandCoordinate1522.M0Norm.norm_all._proof_1_7", "RectangularH3.BandCoordinate1522.M0Norm.exact_all", "RectangularH3.BandCoordinate1522.M0Norm.norm_all"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandArmNormPremises01522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.M0Norm.actualMat", "RectangularH3.BandCoordinate1522.M0Norm.hMark._proof_1", "RectangularH3.BandCoordinate1522.M0Norm.leftMat", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.free_nat._proof_1_1", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.free_rhs_nat._proof_1_1", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.negCast", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.pivot_nat._proof_1_1", "RectangularH3.BandCoordinate1522.M0Norm.hMark", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.free_nat", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.free_rhs_nat", "_private.BandArmNormPremises01522.0.RectangularH3.BandCoordinate1522.M0Norm.pivot_nat", "RectangularH3.BandCoordinate1522.M0Norm.typed_free1522", "RectangularH3.BandCoordinate1522.M0Norm.typed_normalized1522"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandPhysicalArm951522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1522.instFactPrimeOfNatNat_bandPhysicalArm951522._proof_1", "RectangularH3.BandCoordinate1522.instFactPrimeOfNatNat_bandPhysicalArm951522", "RectangularH3.BandCoordinate1522.actual_mark95_arm_containment1522"]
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


#print axioms RectangularH3.BandCoordinate1522.instFactPrimeOfNatNat_bandPhysicalArm951522
