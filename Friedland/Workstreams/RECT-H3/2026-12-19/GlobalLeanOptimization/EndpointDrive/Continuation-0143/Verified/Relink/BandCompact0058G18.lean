import BandCompact0058G18PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW22Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW22Norm1858A", "RectangularH3.LowDeficit.BAND.BandW22Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW22Norm1858B", "RectangularH3.LowDeficit.BAND.BandW22Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW22Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW22Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW22Norm1858R", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW22Norm1858C", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW22Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW22Norm1858L", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W22VExact1858", "RectangularH3.LowDeficit.BAND.band91W22CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW22Kernel1858", "_private.BandW22Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW22Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW22Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22Post1858", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_4", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window22Carry1858", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Read501858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW23Read501858AWords", "RectangularH3.LowDeficit.BAND.BandW23Read501858A", "RectangularH3.LowDeficit.BAND.BandW23Read501858BWords", "RectangularH3.LowDeficit.BAND.BandW23Read501858B", "RectangularH3.LowDeficit.BAND.BandW23Read501858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Read501858BWordRead", "RectangularH3.LowDeficit.BAND.BandW23Read501858QWords", "RectangularH3.LowDeficit.BAND.BandW23Read501858Q", "RectangularH3.LowDeficit.BAND.BandW23Read501858RWords", "RectangularH3.LowDeficit.BAND.BandW23Read501858R", "RectangularH3.LowDeficit.BAND.BandW23Read501858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Read501858Packed", "RectangularH3.LowDeficit.BAND.BandW23Read501858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23OldReader1858", "RectangularH3.LowDeficit.BAND.band91W23OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W23OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W23OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm114/Band91ArmFast1141858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1141858R", "RectangularH3.LowDeficit.BAND.ArmFast1141858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1141858Q", "RectangularH3.LowDeficit.BAND.ArmFast1141858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1141858X", "RectangularH3.LowDeficit.BAND.ArmFast1141858Y", "RectangularH3.LowDeficit.BAND.ArmFast1141858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1141858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1141858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1141858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1141858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1141858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1141858YRead", "_private.Band91ArmFast1141858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1141858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1141858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1141858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1141858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW23Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW23Physical1858A", "RectangularH3.LowDeficit.BAND.BandW23Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW23Physical1858B", "RectangularH3.LowDeficit.BAND.BandW23Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW23Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW23Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW23Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW23Physical1858R", "RectangularH3.LowDeficit.BAND.BandW23Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW23Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW23Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW23Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW23Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm51/Band91ArmFast511858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast511858R", "RectangularH3.LowDeficit.BAND.ArmFast511858Nat", "RectangularH3.LowDeficit.BAND.ArmFast511858Q", "RectangularH3.LowDeficit.BAND.ArmFast511858Quo", "RectangularH3.LowDeficit.BAND.ArmFast511858X", "RectangularH3.LowDeficit.BAND.ArmFast511858Y", "RectangularH3.LowDeficit.BAND.ArmFast511858Weight", "RectangularH3.LowDeficit.BAND.ArmFast511858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858Packed", "RectangularH3.LowDeficit.BAND.ArmFast511858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858XRead", "RectangularH3.LowDeficit.BAND.ArmFast511858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858YRead", "_private.Band91ArmFast511858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast511858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast511858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast511858W", "RectangularH3.LowDeficit.BAND.ArmFast511858Word", "RectangularH3.LowDeficit.BAND.ArmFast511858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast511858AllPackedReads"]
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
#print axioms RectangularH3.LowDeficit.BAND.ArmFast511858YRead._proof_1_1
