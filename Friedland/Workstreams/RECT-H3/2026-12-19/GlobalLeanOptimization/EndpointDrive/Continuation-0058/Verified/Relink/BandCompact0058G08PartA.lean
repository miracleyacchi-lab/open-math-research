import BandCompact0058G07
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window7VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W7Fresh1858", "RectangularH3.LowDeficit.BAND.band91W7OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W7OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W7OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W7Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W7Pick1858", "RectangularH3.LowDeficit.BAND.band91W7Slot1858", "RectangularH3.LowDeficit.BAND.band91W7Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7Support1858", "RectangularH3.LowDeficit.BAND.band91W7Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W7Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W7Weight1858", "RectangularH3.LowDeficit.BAND.band91W7V1858", "RectangularH3.LowDeficit.BAND.band91W7WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window7VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W7VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W7VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW7Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW7Norm1858A", "RectangularH3.LowDeficit.BAND.BandW7Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW7Norm1858B", "RectangularH3.LowDeficit.BAND.BandW7Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW7Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW7Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW7Norm1858R", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW7Norm1858C", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW7Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW7Norm1858L", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window7CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W7CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W7VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W7VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W7VExact1858", "RectangularH3.LowDeficit.BAND.band91W7CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW7Kernel1858", "_private.BandW7Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW7Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW7Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window7Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W7Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W7Post1858", "RectangularH3.LowDeficit.BAND.band91_window7_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window7_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window7_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window7Carry1858", "RectangularH3.LowDeficit.BAND.band91_window7_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Read171858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW8Read171858AWords", "RectangularH3.LowDeficit.BAND.BandW8Read171858A", "RectangularH3.LowDeficit.BAND.BandW8Read171858BWords", "RectangularH3.LowDeficit.BAND.BandW8Read171858B", "RectangularH3.LowDeficit.BAND.BandW8Read171858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Read171858BWordRead", "RectangularH3.LowDeficit.BAND.BandW8Read171858QWords", "RectangularH3.LowDeficit.BAND.BandW8Read171858Q", "RectangularH3.LowDeficit.BAND.BandW8Read171858RWords", "RectangularH3.LowDeficit.BAND.BandW8Read171858R", "RectangularH3.LowDeficit.BAND.BandW8Read171858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Read171858Packed", "RectangularH3.LowDeficit.BAND.BandW8Read171858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window8OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W8OldReader1858", "RectangularH3.LowDeficit.BAND.band91W8OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W8OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W8OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm99/Band91ArmFast991858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast991858R", "RectangularH3.LowDeficit.BAND.ArmFast991858Nat", "RectangularH3.LowDeficit.BAND.ArmFast991858Q", "RectangularH3.LowDeficit.BAND.ArmFast991858Quo", "RectangularH3.LowDeficit.BAND.ArmFast991858X", "RectangularH3.LowDeficit.BAND.ArmFast991858Y", "RectangularH3.LowDeficit.BAND.ArmFast991858Weight", "RectangularH3.LowDeficit.BAND.ArmFast991858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast991858Packed", "RectangularH3.LowDeficit.BAND.ArmFast991858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast991858XRead", "RectangularH3.LowDeficit.BAND.ArmFast991858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast991858YRead", "_private.Band91ArmFast991858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast991858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast991858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast991858Physical", "RectangularH3.LowDeficit.BAND.ArmFast991858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW8Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW8Physical1858A", "RectangularH3.LowDeficit.BAND.BandW8Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW8Physical1858B", "RectangularH3.LowDeficit.BAND.BandW8Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW8Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW8Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW8Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW8Physical1858R", "RectangularH3.LowDeficit.BAND.BandW8Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW8Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW8Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW8Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW8Donor1858FastRead"]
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

#print axioms RectangularH3.LowDeficit.BAND.bandW8Donor1858FastRead
