import BandCompact0058G07PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window6CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W6CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W6VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W6VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W6VExact1858", "RectangularH3.LowDeficit.BAND.band91W6CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW6Kernel1858", "_private.BandW6Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW6Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW6Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window6Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W6Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W6Post1858", "RectangularH3.LowDeficit.BAND.band91_window6_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window6_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window6_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window6Carry1858", "RectangularH3.LowDeficit.BAND.band91_window6_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Read151858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW7Read151858AWords", "RectangularH3.LowDeficit.BAND.BandW7Read151858A", "RectangularH3.LowDeficit.BAND.BandW7Read151858BWords", "RectangularH3.LowDeficit.BAND.BandW7Read151858B", "RectangularH3.LowDeficit.BAND.BandW7Read151858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Read151858BWordRead", "RectangularH3.LowDeficit.BAND.BandW7Read151858QWords", "RectangularH3.LowDeficit.BAND.BandW7Read151858Q", "RectangularH3.LowDeficit.BAND.BandW7Read151858RWords", "RectangularH3.LowDeficit.BAND.BandW7Read151858R", "RectangularH3.LowDeficit.BAND.BandW7Read151858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Read151858Packed", "RectangularH3.LowDeficit.BAND.BandW7Read151858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window7OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W7OldReader1858", "RectangularH3.LowDeficit.BAND.band91W7OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W7OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W7OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W7OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm98/Band91ArmFast981858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast981858R", "RectangularH3.LowDeficit.BAND.ArmFast981858Nat", "RectangularH3.LowDeficit.BAND.ArmFast981858Q", "RectangularH3.LowDeficit.BAND.ArmFast981858Quo", "RectangularH3.LowDeficit.BAND.ArmFast981858X", "RectangularH3.LowDeficit.BAND.ArmFast981858Y", "RectangularH3.LowDeficit.BAND.ArmFast981858Weight", "RectangularH3.LowDeficit.BAND.ArmFast981858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast981858Packed", "RectangularH3.LowDeficit.BAND.ArmFast981858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast981858XRead", "RectangularH3.LowDeficit.BAND.ArmFast981858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast981858YRead", "_private.Band91ArmFast981858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast981858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast981858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast981858Physical", "RectangularH3.LowDeficit.BAND.ArmFast981858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW7Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW7Physical1858A", "RectangularH3.LowDeficit.BAND.BandW7Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW7Physical1858B", "RectangularH3.LowDeficit.BAND.BandW7Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW7Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW7Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW7Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW7Physical1858R", "RectangularH3.LowDeficit.BAND.BandW7Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW7Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW7Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW7Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW7Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW7Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW7Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm16/Band91ArmFast161858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast161858R", "RectangularH3.LowDeficit.BAND.ArmFast161858Nat", "RectangularH3.LowDeficit.BAND.ArmFast161858Q", "RectangularH3.LowDeficit.BAND.ArmFast161858Quo", "RectangularH3.LowDeficit.BAND.ArmFast161858X", "RectangularH3.LowDeficit.BAND.ArmFast161858Y", "RectangularH3.LowDeficit.BAND.ArmFast161858Weight", "RectangularH3.LowDeficit.BAND.ArmFast161858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858Packed", "RectangularH3.LowDeficit.BAND.ArmFast161858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858XRead", "RectangularH3.LowDeficit.BAND.ArmFast161858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858YRead", "_private.Band91ArmFast161858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast161858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast161858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast161858W", "RectangularH3.LowDeficit.BAND.ArmFast161858Word", "RectangularH3.LowDeficit.BAND.ArmFast161858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast161858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm16/Band91Arm16NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm16Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm16NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast161858NN", "RectangularH3.LowDeficit.BAND.nArm161818", "RectangularH3.LowDeficit.BAND.ArmFast161858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858Free", "RectangularH3.LowDeficit.BAND.ArmFast161858QQ", "RectangularH3.LowDeficit.BAND.ArmFast161858RR", "RectangularH3.LowDeficit.BAND.ArmFast161858U", "RectangularH3.LowDeficit.BAND.ArmFast161858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast161858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858Piv", "RectangularH3.LowDeficit.BAND.ArmFast161858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast161858Rel", "RectangularH3.LowDeficit.BAND.arm16_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm17/Band91ArmFast171858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast171858R", "RectangularH3.LowDeficit.BAND.ArmFast171858Nat", "RectangularH3.LowDeficit.BAND.ArmFast171858Q", "RectangularH3.LowDeficit.BAND.ArmFast171858Quo", "RectangularH3.LowDeficit.BAND.ArmFast171858X", "RectangularH3.LowDeficit.BAND.ArmFast171858Y", "RectangularH3.LowDeficit.BAND.ArmFast171858Weight", "RectangularH3.LowDeficit.BAND.ArmFast171858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858Packed", "RectangularH3.LowDeficit.BAND.ArmFast171858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858XRead", "RectangularH3.LowDeficit.BAND.ArmFast171858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858YRead", "_private.Band91ArmFast171858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast171858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast171858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast171858W", "RectangularH3.LowDeficit.BAND.ArmFast171858Word", "RectangularH3.LowDeficit.BAND.ArmFast171858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast171858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm17/Band91Arm17NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm17Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm17NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast171858NN", "RectangularH3.LowDeficit.BAND.nArm171818", "RectangularH3.LowDeficit.BAND.ArmFast171858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858Free", "RectangularH3.LowDeficit.BAND.ArmFast171858QQ", "RectangularH3.LowDeficit.BAND.ArmFast171858RR", "RectangularH3.LowDeficit.BAND.ArmFast171858U", "RectangularH3.LowDeficit.BAND.ArmFast171858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast171858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858Piv", "RectangularH3.LowDeficit.BAND.ArmFast171858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast171858Rel", "RectangularH3.LowDeficit.BAND.arm17_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm17NativeKernel1818
