import BandCompact0058G11PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW12Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW12Norm1858A", "RectangularH3.LowDeficit.BAND.BandW12Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW12Norm1858B", "RectangularH3.LowDeficit.BAND.BandW12Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW12Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW12Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW12Norm1858R", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW12Norm1858C", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW12Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW12Norm1858L", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W12VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W12VExact1858", "RectangularH3.LowDeficit.BAND.band91W12CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW12Kernel1858", "_private.BandW12Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW12Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW12Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12Post1858", "RectangularH3.LowDeficit.BAND.band91_window12_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window12_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window12_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window12Carry1858", "RectangularH3.LowDeficit.BAND.band91_window12_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW13Read281858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW13Read281858AWords", "RectangularH3.LowDeficit.BAND.BandW13Read281858A", "RectangularH3.LowDeficit.BAND.BandW13Read281858BWords", "RectangularH3.LowDeficit.BAND.BandW13Read281858B", "RectangularH3.LowDeficit.BAND.BandW13Read281858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Read281858BWordRead", "RectangularH3.LowDeficit.BAND.BandW13Read281858QWords", "RectangularH3.LowDeficit.BAND.BandW13Read281858Q", "RectangularH3.LowDeficit.BAND.BandW13Read281858RWords", "RectangularH3.LowDeficit.BAND.BandW13Read281858R", "RectangularH3.LowDeficit.BAND.BandW13Read281858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Read281858Packed", "RectangularH3.LowDeficit.BAND.BandW13Read281858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window13OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W13OldReader1858", "RectangularH3.LowDeficit.BAND.band91W13OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W13OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W13OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm104/Band91ArmFast1041858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1041858R", "RectangularH3.LowDeficit.BAND.ArmFast1041858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1041858Q", "RectangularH3.LowDeficit.BAND.ArmFast1041858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1041858X", "RectangularH3.LowDeficit.BAND.ArmFast1041858Y", "RectangularH3.LowDeficit.BAND.ArmFast1041858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1041858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1041858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1041858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1041858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1041858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1041858YRead", "_private.Band91ArmFast1041858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1041858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1041858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1041858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1041858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW13Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW13Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW13Physical1858A", "RectangularH3.LowDeficit.BAND.BandW13Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW13Physical1858B", "RectangularH3.LowDeficit.BAND.BandW13Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW13Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW13Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW13Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW13Physical1858R", "RectangularH3.LowDeficit.BAND.BandW13Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW13Physical1858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW13Physical1858Packed._proof_1_1
