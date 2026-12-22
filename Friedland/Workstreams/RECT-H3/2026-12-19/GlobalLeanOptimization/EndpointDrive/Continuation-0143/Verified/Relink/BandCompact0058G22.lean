import BandCompact0058G22PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW28Norm1858C", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW28Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW28Norm1858L", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W28CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W28VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W28VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W28VExact1858", "RectangularH3.LowDeficit.BAND.band91W28CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW28Kernel1858", "_private.BandW28Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW28Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW28Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W28Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W28Post1858", "RectangularH3.LowDeficit.BAND.band91_window28_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window28_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window28_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window28Carry1858", "RectangularH3.LowDeficit.BAND.band91_window28_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Read631858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW29Read631858AWords", "RectangularH3.LowDeficit.BAND.BandW29Read631858A", "RectangularH3.LowDeficit.BAND.BandW29Read631858BWords", "RectangularH3.LowDeficit.BAND.BandW29Read631858B", "RectangularH3.LowDeficit.BAND.BandW29Read631858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Read631858BWordRead", "RectangularH3.LowDeficit.BAND.BandW29Read631858QWords", "RectangularH3.LowDeficit.BAND.BandW29Read631858Q", "RectangularH3.LowDeficit.BAND.BandW29Read631858RWords", "RectangularH3.LowDeficit.BAND.BandW29Read631858R", "RectangularH3.LowDeficit.BAND.BandW29Read631858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Read631858Packed", "RectangularH3.LowDeficit.BAND.BandW29Read631858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W29OldReader1858", "RectangularH3.LowDeficit.BAND.band91W29OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W29OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W29OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W29OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm120/Band91ArmFast1201858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1201858R", "RectangularH3.LowDeficit.BAND.ArmFast1201858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1201858Q", "RectangularH3.LowDeficit.BAND.ArmFast1201858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1201858X", "RectangularH3.LowDeficit.BAND.ArmFast1201858Y", "RectangularH3.LowDeficit.BAND.ArmFast1201858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1201858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1201858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1201858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1201858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1201858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1201858YRead", "_private.Band91ArmFast1201858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1201858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1201858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1201858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1201858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW29Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW29Physical1858A", "RectangularH3.LowDeficit.BAND.BandW29Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW29Physical1858B", "RectangularH3.LowDeficit.BAND.BandW29Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW29Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW29Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW29Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW29Physical1858R", "RectangularH3.LowDeficit.BAND.BandW29Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW29Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW29Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW29Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW29Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW29Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm64/Band91ArmFast641858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast641858R", "RectangularH3.LowDeficit.BAND.ArmFast641858Nat", "RectangularH3.LowDeficit.BAND.ArmFast641858Q", "RectangularH3.LowDeficit.BAND.ArmFast641858Quo", "RectangularH3.LowDeficit.BAND.ArmFast641858X", "RectangularH3.LowDeficit.BAND.ArmFast641858Y", "RectangularH3.LowDeficit.BAND.ArmFast641858Weight", "RectangularH3.LowDeficit.BAND.ArmFast641858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858Packed", "RectangularH3.LowDeficit.BAND.ArmFast641858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858XRead", "RectangularH3.LowDeficit.BAND.ArmFast641858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858YRead", "_private.Band91ArmFast641858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast641858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast641858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast641858W", "RectangularH3.LowDeficit.BAND.ArmFast641858Word", "RectangularH3.LowDeficit.BAND.ArmFast641858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast641858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm64/Band91Arm64NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm64Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm64NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast641858NN", "RectangularH3.LowDeficit.BAND.nArm641818", "RectangularH3.LowDeficit.BAND.ArmFast641858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858Free", "RectangularH3.LowDeficit.BAND.ArmFast641858QQ", "RectangularH3.LowDeficit.BAND.ArmFast641858RR", "RectangularH3.LowDeficit.BAND.ArmFast641858U", "RectangularH3.LowDeficit.BAND.ArmFast641858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast641858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858Piv", "RectangularH3.LowDeficit.BAND.ArmFast641858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast641858Rel", "RectangularH3.LowDeficit.BAND.arm64_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm65/Band91ArmFast651858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast651858R", "RectangularH3.LowDeficit.BAND.ArmFast651858Nat", "RectangularH3.LowDeficit.BAND.ArmFast651858Q", "RectangularH3.LowDeficit.BAND.ArmFast651858Quo", "RectangularH3.LowDeficit.BAND.ArmFast651858X", "RectangularH3.LowDeficit.BAND.ArmFast651858Y", "RectangularH3.LowDeficit.BAND.ArmFast651858Weight", "RectangularH3.LowDeficit.BAND.ArmFast651858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858Packed", "RectangularH3.LowDeficit.BAND.ArmFast651858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858XRead", "RectangularH3.LowDeficit.BAND.ArmFast651858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858YRead", "_private.Band91ArmFast651858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast651858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast651858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast651858W", "RectangularH3.LowDeficit.BAND.ArmFast651858Word", "RectangularH3.LowDeficit.BAND.ArmFast651858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast651858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast651858AllPackedReads"]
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
#print axioms RectangularH3.LowDeficit.BAND.ArmFast651858YRead._proof_1_1
