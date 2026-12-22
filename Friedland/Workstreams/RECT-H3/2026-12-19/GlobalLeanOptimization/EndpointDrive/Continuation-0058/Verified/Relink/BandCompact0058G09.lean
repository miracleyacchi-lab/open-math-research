import BandCompact0058G09PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window9CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W9CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W9VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W9VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W9VExact1858", "RectangularH3.LowDeficit.BAND.band91W9CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW9Kernel1858", "_private.BandW9Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW9Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW9Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window9Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W9Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W9Post1858", "RectangularH3.LowDeficit.BAND.band91_window9_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window9_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window9_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window9Carry1858", "RectangularH3.LowDeficit.BAND.band91_window9_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Read211858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW10Read211858AWords", "RectangularH3.LowDeficit.BAND.BandW10Read211858A", "RectangularH3.LowDeficit.BAND.BandW10Read211858BWords", "RectangularH3.LowDeficit.BAND.BandW10Read211858B", "RectangularH3.LowDeficit.BAND.BandW10Read211858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Read211858BWordRead", "RectangularH3.LowDeficit.BAND.BandW10Read211858QWords", "RectangularH3.LowDeficit.BAND.BandW10Read211858Q", "RectangularH3.LowDeficit.BAND.BandW10Read211858RWords", "RectangularH3.LowDeficit.BAND.BandW10Read211858R", "RectangularH3.LowDeficit.BAND.BandW10Read211858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Read211858Packed", "RectangularH3.LowDeficit.BAND.BandW10Read211858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window10OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W10OldReader1858", "RectangularH3.LowDeficit.BAND.band91W10OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W10OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W10OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W10OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm101/Band91ArmFast1011858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1011858R", "RectangularH3.LowDeficit.BAND.ArmFast1011858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1011858Q", "RectangularH3.LowDeficit.BAND.ArmFast1011858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1011858X", "RectangularH3.LowDeficit.BAND.ArmFast1011858Y", "RectangularH3.LowDeficit.BAND.ArmFast1011858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1011858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1011858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1011858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1011858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1011858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1011858YRead", "_private.Band91ArmFast1011858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1011858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1011858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1011858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1011858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW10Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW10Physical1858A", "RectangularH3.LowDeficit.BAND.BandW10Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW10Physical1858B", "RectangularH3.LowDeficit.BAND.BandW10Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW10Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW10Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW10Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW10Physical1858R", "RectangularH3.LowDeficit.BAND.BandW10Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW10Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW10Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW10Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW10Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW10Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW10Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm22/Band91ArmFast221858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast221858R", "RectangularH3.LowDeficit.BAND.ArmFast221858Nat", "RectangularH3.LowDeficit.BAND.ArmFast221858Q", "RectangularH3.LowDeficit.BAND.ArmFast221858Quo", "RectangularH3.LowDeficit.BAND.ArmFast221858X", "RectangularH3.LowDeficit.BAND.ArmFast221858Y", "RectangularH3.LowDeficit.BAND.ArmFast221858Weight", "RectangularH3.LowDeficit.BAND.ArmFast221858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858Packed", "RectangularH3.LowDeficit.BAND.ArmFast221858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858XRead", "RectangularH3.LowDeficit.BAND.ArmFast221858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858YRead", "_private.Band91ArmFast221858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast221858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast221858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast221858W", "RectangularH3.LowDeficit.BAND.ArmFast221858Word", "RectangularH3.LowDeficit.BAND.ArmFast221858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast221858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm22/Band91Arm22NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm22Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm22NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast221858NN", "RectangularH3.LowDeficit.BAND.nArm221818", "RectangularH3.LowDeficit.BAND.ArmFast221858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858Free", "RectangularH3.LowDeficit.BAND.ArmFast221858QQ", "RectangularH3.LowDeficit.BAND.ArmFast221858RR", "RectangularH3.LowDeficit.BAND.ArmFast221858U", "RectangularH3.LowDeficit.BAND.ArmFast221858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast221858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858Piv", "RectangularH3.LowDeficit.BAND.ArmFast221858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast221858Rel", "RectangularH3.LowDeficit.BAND.arm22_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm23/Band91ArmFast231858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast231858R", "RectangularH3.LowDeficit.BAND.ArmFast231858Nat", "RectangularH3.LowDeficit.BAND.ArmFast231858Q", "RectangularH3.LowDeficit.BAND.ArmFast231858Quo", "RectangularH3.LowDeficit.BAND.ArmFast231858X", "RectangularH3.LowDeficit.BAND.ArmFast231858Y", "RectangularH3.LowDeficit.BAND.ArmFast231858Weight", "RectangularH3.LowDeficit.BAND.ArmFast231858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858Packed", "RectangularH3.LowDeficit.BAND.ArmFast231858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858XRead", "RectangularH3.LowDeficit.BAND.ArmFast231858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858YRead", "_private.Band91ArmFast231858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast231858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast231858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast231858W", "RectangularH3.LowDeficit.BAND.ArmFast231858Word", "RectangularH3.LowDeficit.BAND.ArmFast231858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast231858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm23/Band91Arm23NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm23Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm23NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast231858NN", "RectangularH3.LowDeficit.BAND.nArm231818", "RectangularH3.LowDeficit.BAND.ArmFast231858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858Free", "RectangularH3.LowDeficit.BAND.ArmFast231858QQ", "RectangularH3.LowDeficit.BAND.ArmFast231858RR", "RectangularH3.LowDeficit.BAND.ArmFast231858U", "RectangularH3.LowDeficit.BAND.ArmFast231858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast231858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858Piv", "RectangularH3.LowDeficit.BAND.ArmFast231858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast231858Rel", "RectangularH3.LowDeficit.BAND.arm23_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm23NativeKernel1818
