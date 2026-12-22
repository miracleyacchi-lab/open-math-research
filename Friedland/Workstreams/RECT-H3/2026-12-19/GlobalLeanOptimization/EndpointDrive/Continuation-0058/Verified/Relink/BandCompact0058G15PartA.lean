import BandCompact0058G14
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window17VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W17Fresh1858", "RectangularH3.LowDeficit.BAND.band91W17OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W17OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W17OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W17Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W17Pick1858", "RectangularH3.LowDeficit.BAND.band91W17Slot1858", "RectangularH3.LowDeficit.BAND.band91W17Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17Support1858", "RectangularH3.LowDeficit.BAND.band91W17Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W17Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W17Weight1858", "RectangularH3.LowDeficit.BAND.band91W17V1858", "RectangularH3.LowDeficit.BAND.band91W17WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window17VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W17VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W17VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW17Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW17Norm1858A", "RectangularH3.LowDeficit.BAND.BandW17Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW17Norm1858B", "RectangularH3.LowDeficit.BAND.BandW17Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW17Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW17Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW17Norm1858R", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW17Norm1858C", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW17Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW17Norm1858L", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window17CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W17CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W17VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W17VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W17VExact1858", "RectangularH3.LowDeficit.BAND.band91W17CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW17Kernel1858", "_private.BandW17Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW17Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW17Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window17Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W17Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W17Post1858", "RectangularH3.LowDeficit.BAND.band91_window17_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window17_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window17_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window17Carry1858", "RectangularH3.LowDeficit.BAND.band91_window17_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Read391858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW18Read391858AWords", "RectangularH3.LowDeficit.BAND.BandW18Read391858A", "RectangularH3.LowDeficit.BAND.BandW18Read391858BWords", "RectangularH3.LowDeficit.BAND.BandW18Read391858B", "RectangularH3.LowDeficit.BAND.BandW18Read391858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Read391858BWordRead", "RectangularH3.LowDeficit.BAND.BandW18Read391858QWords", "RectangularH3.LowDeficit.BAND.BandW18Read391858Q", "RectangularH3.LowDeficit.BAND.BandW18Read391858RWords", "RectangularH3.LowDeficit.BAND.BandW18Read391858R", "RectangularH3.LowDeficit.BAND.BandW18Read391858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Read391858Packed", "RectangularH3.LowDeficit.BAND.BandW18Read391858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window18OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W18OldReader1858", "RectangularH3.LowDeficit.BAND.band91W18OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W18OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W18OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm109/Band91ArmFast1091858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1091858R", "RectangularH3.LowDeficit.BAND.ArmFast1091858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1091858Q", "RectangularH3.LowDeficit.BAND.ArmFast1091858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1091858X", "RectangularH3.LowDeficit.BAND.ArmFast1091858Y", "RectangularH3.LowDeficit.BAND.ArmFast1091858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1091858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1091858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1091858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1091858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1091858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1091858YRead", "_private.Band91ArmFast1091858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1091858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1091858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1091858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1091858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW18Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW18Physical1858A", "RectangularH3.LowDeficit.BAND.BandW18Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW18Physical1858B", "RectangularH3.LowDeficit.BAND.BandW18Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW18Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW18Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW18Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW18Physical1858R", "RectangularH3.LowDeficit.BAND.BandW18Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW18Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW18Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW18Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW18Donor1858FastRead"]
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

#print axioms RectangularH3.LowDeficit.BAND.bandW18Donor1858FastRead
