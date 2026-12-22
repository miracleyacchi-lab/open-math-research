import BandCompact0058G22
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm65/Band91Arm65NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm65Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm65NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast651858NN", "RectangularH3.LowDeficit.BAND.nArm651818", "RectangularH3.LowDeficit.BAND.ArmFast651858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858Free", "RectangularH3.LowDeficit.BAND.ArmFast651858QQ", "RectangularH3.LowDeficit.BAND.ArmFast651858RR", "RectangularH3.LowDeficit.BAND.ArmFast651858U", "RectangularH3.LowDeficit.BAND.ArmFast651858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast651858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858Piv", "RectangularH3.LowDeficit.BAND.ArmFast651858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858Rel", "RectangularH3.LowDeficit.BAND.arm65_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW29Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW29Norm1858A", "RectangularH3.LowDeficit.BAND.BandW29Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW29Norm1858B", "RectangularH3.LowDeficit.BAND.BandW29Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW29Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW29Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW29Norm1858R", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW29Norm1858C", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW29Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW29Norm1858L", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W29CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W29Fresh1858", "RectangularH3.LowDeficit.BAND.band91W29OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W29OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W29Slot1858", "RectangularH3.LowDeficit.BAND.band91W29Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W29Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W29Weight1858", "RectangularH3.LowDeficit.BAND.band91W29V1858", "RectangularH3.LowDeficit.BAND.band91W29VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W29VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W29VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W29VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29VRows01858", "RectangularH3.LowDeficit.BAND.band91W29VExact1858", "RectangularH3.LowDeficit.BAND.band91W29CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W29OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W29Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W29Pick1858", "RectangularH3.LowDeficit.BAND.band91W29Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29Support1858", "RectangularH3.LowDeficit.BAND.band91W29WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW29Kernel1858", "_private.BandW29Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW29Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW29Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W29Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W29Post1858", "RectangularH3.LowDeficit.BAND.band91_window29_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window29_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window29_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window29Carry1858", "RectangularH3.LowDeficit.BAND.band91_window29_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Read651858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW30Read651858AWords", "RectangularH3.LowDeficit.BAND.BandW30Read651858A", "RectangularH3.LowDeficit.BAND.BandW30Read651858BWords", "RectangularH3.LowDeficit.BAND.BandW30Read651858B", "RectangularH3.LowDeficit.BAND.BandW30Read651858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Read651858BWordRead", "RectangularH3.LowDeficit.BAND.BandW30Read651858QWords", "RectangularH3.LowDeficit.BAND.BandW30Read651858Q", "RectangularH3.LowDeficit.BAND.BandW30Read651858RWords", "RectangularH3.LowDeficit.BAND.BandW30Read651858R", "RectangularH3.LowDeficit.BAND.BandW30Read651858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Read651858Packed", "RectangularH3.LowDeficit.BAND.BandW30Read651858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W30OldReader1858", "RectangularH3.LowDeficit.BAND.band91W30OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W30OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W30OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm121/Band91ArmFast1211858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1211858R", "RectangularH3.LowDeficit.BAND.ArmFast1211858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1211858Q", "RectangularH3.LowDeficit.BAND.ArmFast1211858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1211858X", "RectangularH3.LowDeficit.BAND.ArmFast1211858Y", "RectangularH3.LowDeficit.BAND.ArmFast1211858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1211858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1211858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1211858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1211858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1211858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1211858YRead", "_private.Band91ArmFast1211858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1211858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1211858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1211858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1211858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW30Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW30Physical1858A", "RectangularH3.LowDeficit.BAND.BandW30Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW30Physical1858B", "RectangularH3.LowDeficit.BAND.BandW30Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW30Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW30Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW30Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW30Physical1858R", "RectangularH3.LowDeficit.BAND.BandW30Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW30Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW30Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW30Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW30Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm66/Band91ArmFast661858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast661858R", "RectangularH3.LowDeficit.BAND.ArmFast661858Nat", "RectangularH3.LowDeficit.BAND.ArmFast661858Q", "RectangularH3.LowDeficit.BAND.ArmFast661858Quo", "RectangularH3.LowDeficit.BAND.ArmFast661858X", "RectangularH3.LowDeficit.BAND.ArmFast661858Y", "RectangularH3.LowDeficit.BAND.ArmFast661858Weight", "RectangularH3.LowDeficit.BAND.ArmFast661858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858Packed", "RectangularH3.LowDeficit.BAND.ArmFast661858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858XRead", "RectangularH3.LowDeficit.BAND.ArmFast661858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858YRead", "_private.Band91ArmFast661858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast661858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast661858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast661858W", "RectangularH3.LowDeficit.BAND.ArmFast661858Word", "RectangularH3.LowDeficit.BAND.ArmFast661858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast661858AllPackedReads"]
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

#print axioms RectangularH3.LowDeficit.BAND.ArmFast661858AllPackedReads
