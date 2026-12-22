import BandCompact0058G09
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window10VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W10Fresh1858", "RectangularH3.LowDeficit.BAND.band91W10OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W10OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W10OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W10Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W10Pick1858", "RectangularH3.LowDeficit.BAND.band91W10Slot1858", "RectangularH3.LowDeficit.BAND.band91W10Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10Support1858", "RectangularH3.LowDeficit.BAND.band91W10Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W10Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W10Weight1858", "RectangularH3.LowDeficit.BAND.band91W10V1858", "RectangularH3.LowDeficit.BAND.band91W10WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window10VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W10VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W10VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW10Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW10Norm1858A", "RectangularH3.LowDeficit.BAND.BandW10Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW10Norm1858B", "RectangularH3.LowDeficit.BAND.BandW10Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW10Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW10Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW10Norm1858R", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW10Norm1858C", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW10Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW10Norm1858L", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window10CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W10CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W10VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W10VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W10VExact1858", "RectangularH3.LowDeficit.BAND.band91W10CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW10Kernel1858", "_private.BandW10Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW10Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW10Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window10Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W10Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W10Post1858", "RectangularH3.LowDeficit.BAND.band91_window10_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window10_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window10_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window10Carry1858", "RectangularH3.LowDeficit.BAND.band91_window10_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91FirstBlockExit1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91_first_block_zero1858._proof_1_1", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91FirstBlockExit1858", "RectangularH3.LowDeficit.BAND.band91_first_block_zero1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm102/Band91ArmFast1021858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1021858R", "RectangularH3.LowDeficit.BAND.ArmFast1021858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1021858Q", "RectangularH3.LowDeficit.BAND.ArmFast1021858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1021858X", "RectangularH3.LowDeficit.BAND.ArmFast1021858Y", "RectangularH3.LowDeficit.BAND.ArmFast1021858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1021858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1021858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1021858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1021858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1021858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1021858YRead", "_private.Band91ArmFast1021858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1021858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1021858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1021858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1021858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/BandW11Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW11Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW11Physical1858A", "RectangularH3.LowDeficit.BAND.BandW11Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW11Physical1858B", "RectangularH3.LowDeficit.BAND.BandW11Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW11Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW11Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW11Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW11Physical1858R", "RectangularH3.LowDeficit.BAND.BandW11Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW11Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/BandW11Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW11Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW11Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW11Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm24/Band91ArmFast241858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast241858R", "RectangularH3.LowDeficit.BAND.ArmFast241858Nat", "RectangularH3.LowDeficit.BAND.ArmFast241858Q", "RectangularH3.LowDeficit.BAND.ArmFast241858Quo", "RectangularH3.LowDeficit.BAND.ArmFast241858X", "RectangularH3.LowDeficit.BAND.ArmFast241858Y", "RectangularH3.LowDeficit.BAND.ArmFast241858Weight", "RectangularH3.LowDeficit.BAND.ArmFast241858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858Packed", "RectangularH3.LowDeficit.BAND.ArmFast241858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858XRead", "RectangularH3.LowDeficit.BAND.ArmFast241858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858YRead", "_private.Band91ArmFast241858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast241858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast241858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast241858W", "RectangularH3.LowDeficit.BAND.ArmFast241858Word", "RectangularH3.LowDeficit.BAND.ArmFast241858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast241858AllPackedReads"]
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

#print axioms RectangularH3.LowDeficit.BAND.ArmFast241858AllPackedReads
