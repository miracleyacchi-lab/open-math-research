import BandCompact0058G19
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW24Kernel1858", "_private.BandW24Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW24Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW24Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W24Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W24Post1858", "RectangularH3.LowDeficit.BAND.band91_window24_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window24_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window24_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window24Carry1858", "RectangularH3.LowDeficit.BAND.band91_window24_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Read541858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW25Read541858AWords", "RectangularH3.LowDeficit.BAND.BandW25Read541858A", "RectangularH3.LowDeficit.BAND.BandW25Read541858BWords", "RectangularH3.LowDeficit.BAND.BandW25Read541858B", "RectangularH3.LowDeficit.BAND.BandW25Read541858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Read541858BWordRead", "RectangularH3.LowDeficit.BAND.BandW25Read541858QWords", "RectangularH3.LowDeficit.BAND.BandW25Read541858Q", "RectangularH3.LowDeficit.BAND.BandW25Read541858RWords", "RectangularH3.LowDeficit.BAND.BandW25Read541858R", "RectangularH3.LowDeficit.BAND.BandW25Read541858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Read541858Packed", "RectangularH3.LowDeficit.BAND.BandW25Read541858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W25OldReader1858", "RectangularH3.LowDeficit.BAND.band91W25OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W25OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W25OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm116/Band91ArmFast1161858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1161858R", "RectangularH3.LowDeficit.BAND.ArmFast1161858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1161858Q", "RectangularH3.LowDeficit.BAND.ArmFast1161858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1161858X", "RectangularH3.LowDeficit.BAND.ArmFast1161858Y", "RectangularH3.LowDeficit.BAND.ArmFast1161858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1161858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1161858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1161858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1161858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1161858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1161858YRead", "_private.Band91ArmFast1161858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1161858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1161858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1161858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1161858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW25Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW25Physical1858A", "RectangularH3.LowDeficit.BAND.BandW25Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW25Physical1858B", "RectangularH3.LowDeficit.BAND.BandW25Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW25Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW25Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW25Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW25Physical1858R", "RectangularH3.LowDeficit.BAND.BandW25Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW25Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW25Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW25Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW25Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm55/Band91ArmFast551858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast551858R", "RectangularH3.LowDeficit.BAND.ArmFast551858Nat", "RectangularH3.LowDeficit.BAND.ArmFast551858Q", "RectangularH3.LowDeficit.BAND.ArmFast551858Quo", "RectangularH3.LowDeficit.BAND.ArmFast551858X", "RectangularH3.LowDeficit.BAND.ArmFast551858Y", "RectangularH3.LowDeficit.BAND.ArmFast551858Weight", "RectangularH3.LowDeficit.BAND.ArmFast551858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858Packed", "RectangularH3.LowDeficit.BAND.ArmFast551858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858XRead", "RectangularH3.LowDeficit.BAND.ArmFast551858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858YRead", "_private.Band91ArmFast551858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast551858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast551858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast551858W", "RectangularH3.LowDeficit.BAND.ArmFast551858Word", "RectangularH3.LowDeficit.BAND.ArmFast551858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast551858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm55/Band91Arm55NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm55Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm55NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast551858NN", "RectangularH3.LowDeficit.BAND.nArm551818", "RectangularH3.LowDeficit.BAND.ArmFast551858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858Free", "RectangularH3.LowDeficit.BAND.ArmFast551858QQ", "RectangularH3.LowDeficit.BAND.ArmFast551858RR", "RectangularH3.LowDeficit.BAND.ArmFast551858U", "RectangularH3.LowDeficit.BAND.ArmFast551858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast551858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858Piv", "RectangularH3.LowDeficit.BAND.ArmFast551858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast551858Rel", "RectangularH3.LowDeficit.BAND.arm55_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm56/Band91ArmFast561858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast561858R", "RectangularH3.LowDeficit.BAND.ArmFast561858Nat", "RectangularH3.LowDeficit.BAND.ArmFast561858Q", "RectangularH3.LowDeficit.BAND.ArmFast561858Quo", "RectangularH3.LowDeficit.BAND.ArmFast561858X", "RectangularH3.LowDeficit.BAND.ArmFast561858Y", "RectangularH3.LowDeficit.BAND.ArmFast561858Weight", "RectangularH3.LowDeficit.BAND.ArmFast561858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858Packed", "RectangularH3.LowDeficit.BAND.ArmFast561858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858XRead", "RectangularH3.LowDeficit.BAND.ArmFast561858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858YRead", "_private.Band91ArmFast561858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast561858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast561858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast561858W", "RectangularH3.LowDeficit.BAND.ArmFast561858Word", "RectangularH3.LowDeficit.BAND.ArmFast561858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast561858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm56/Band91Arm56NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm56Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm56NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast561858NN", "RectangularH3.LowDeficit.BAND.nArm561818", "RectangularH3.LowDeficit.BAND.ArmFast561858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858Free", "RectangularH3.LowDeficit.BAND.ArmFast561858QQ", "RectangularH3.LowDeficit.BAND.ArmFast561858RR", "RectangularH3.LowDeficit.BAND.ArmFast561858U", "RectangularH3.LowDeficit.BAND.ArmFast561858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast561858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858Piv", "RectangularH3.LowDeficit.BAND.ArmFast561858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast561858Rel", "RectangularH3.LowDeficit.BAND.arm56_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW25Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW25Norm1858A", "RectangularH3.LowDeficit.BAND.BandW25Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW25Norm1858B", "RectangularH3.LowDeficit.BAND.BandW25Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW25Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW25Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW25Norm1858R", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Exact"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW25Norm1858Exact
