import BandCompact0058G16
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window20VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W20Fresh1858", "RectangularH3.LowDeficit.BAND.band91W20OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W20OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W20OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W20Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W20Pick1858", "RectangularH3.LowDeficit.BAND.band91W20Slot1858", "RectangularH3.LowDeficit.BAND.band91W20Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20Support1858", "RectangularH3.LowDeficit.BAND.band91W20Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W20Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W20Weight1858", "RectangularH3.LowDeficit.BAND.band91W20V1858", "RectangularH3.LowDeficit.BAND.band91W20WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window20VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W20VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W20VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW20Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW20Norm1858A", "RectangularH3.LowDeficit.BAND.BandW20Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW20Norm1858B", "RectangularH3.LowDeficit.BAND.BandW20Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW20Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW20Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW20Norm1858R", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW20Norm1858C", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW20Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW20Norm1858L", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window20CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W20CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W20VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W20VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W20VExact1858", "RectangularH3.LowDeficit.BAND.band91W20CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW20Kernel1858", "_private.BandW20Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW20Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW20Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window20Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W20Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W20Post1858", "RectangularH3.LowDeficit.BAND.band91_window20_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window20_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window20_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window20Carry1858", "RectangularH3.LowDeficit.BAND.band91_window20_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Read451858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW21Read451858AWords", "RectangularH3.LowDeficit.BAND.BandW21Read451858A", "RectangularH3.LowDeficit.BAND.BandW21Read451858BWords", "RectangularH3.LowDeficit.BAND.BandW21Read451858B", "RectangularH3.LowDeficit.BAND.BandW21Read451858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Read451858BWordRead", "RectangularH3.LowDeficit.BAND.BandW21Read451858QWords", "RectangularH3.LowDeficit.BAND.BandW21Read451858Q", "RectangularH3.LowDeficit.BAND.BandW21Read451858RWords", "RectangularH3.LowDeficit.BAND.BandW21Read451858R", "RectangularH3.LowDeficit.BAND.BandW21Read451858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Read451858Packed", "RectangularH3.LowDeficit.BAND.BandW21Read451858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window21OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W21OldReader1858", "RectangularH3.LowDeficit.BAND.band91W21OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W21OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W21OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm112/Band91ArmFast1121858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1121858R", "RectangularH3.LowDeficit.BAND.ArmFast1121858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1121858Q", "RectangularH3.LowDeficit.BAND.ArmFast1121858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1121858X", "RectangularH3.LowDeficit.BAND.ArmFast1121858Y", "RectangularH3.LowDeficit.BAND.ArmFast1121858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1121858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1121858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1121858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1121858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1121858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1121858YRead", "_private.Band91ArmFast1121858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1121858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1121858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1121858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1121858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW21Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW21Physical1858A", "RectangularH3.LowDeficit.BAND.BandW21Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW21Physical1858B", "RectangularH3.LowDeficit.BAND.BandW21Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW21Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW21Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW21Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW21Physical1858R", "RectangularH3.LowDeficit.BAND.BandW21Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW21Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW21Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW21Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW21Donor1858FastRead"]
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

#print axioms RectangularH3.LowDeficit.BAND.bandW21Donor1858FastRead
