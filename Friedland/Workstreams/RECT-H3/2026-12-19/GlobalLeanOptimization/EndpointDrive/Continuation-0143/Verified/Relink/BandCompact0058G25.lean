import BandCompact0058G25PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW33Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW33Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW33Norm1858A", "RectangularH3.LowDeficit.BAND.BandW33Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW33Norm1858B", "RectangularH3.LowDeficit.BAND.BandW33Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW33Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW33Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW33Norm1858R", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW33Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW33Norm1858C", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW33Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW33Norm1858L", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W33VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W33VExact1858", "RectangularH3.LowDeficit.BAND.band91W33CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW33Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW33Kernel1858", "_private.BandW33Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW33Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW33Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33Post1858", "RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858._proof_1_4", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window33Carry1858", "RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Read741858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW34Read741858AWords", "RectangularH3.LowDeficit.BAND.BandW34Read741858A", "RectangularH3.LowDeficit.BAND.BandW34Read741858BWords", "RectangularH3.LowDeficit.BAND.BandW34Read741858B", "RectangularH3.LowDeficit.BAND.BandW34Read741858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Read741858BWordRead", "RectangularH3.LowDeficit.BAND.BandW34Read741858QWords", "RectangularH3.LowDeficit.BAND.BandW34Read741858Q", "RectangularH3.LowDeficit.BAND.BandW34Read741858RWords", "RectangularH3.LowDeficit.BAND.BandW34Read741858R", "RectangularH3.LowDeficit.BAND.BandW34Read741858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Read741858Packed", "RectangularH3.LowDeficit.BAND.BandW34Read741858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34OldReader1858", "RectangularH3.LowDeficit.BAND.band91W34OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W34OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W34OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm125/Band91ArmFast1251858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1251858R", "RectangularH3.LowDeficit.BAND.ArmFast1251858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1251858Q", "RectangularH3.LowDeficit.BAND.ArmFast1251858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1251858X", "RectangularH3.LowDeficit.BAND.ArmFast1251858Y", "RectangularH3.LowDeficit.BAND.ArmFast1251858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1251858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1251858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1251858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1251858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1251858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1251858YRead", "_private.Band91ArmFast1251858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1251858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1251858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1251858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1251858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW34Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW34Physical1858A", "RectangularH3.LowDeficit.BAND.BandW34Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW34Physical1858B", "RectangularH3.LowDeficit.BAND.BandW34Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW34Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW34Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW34Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW34Physical1858R", "RectangularH3.LowDeficit.BAND.BandW34Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW34Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW34Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW34Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW34Donor1858FastRead"]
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
#print axioms RectangularH3.LowDeficit.BAND.bandW34Donor1858FastRead
