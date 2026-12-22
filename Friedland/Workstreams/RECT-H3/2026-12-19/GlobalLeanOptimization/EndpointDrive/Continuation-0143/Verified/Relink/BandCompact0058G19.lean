import BandCompact0058G19PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Read521858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW24Read521858AWords", "RectangularH3.LowDeficit.BAND.BandW24Read521858A", "RectangularH3.LowDeficit.BAND.BandW24Read521858BWords", "RectangularH3.LowDeficit.BAND.BandW24Read521858B", "RectangularH3.LowDeficit.BAND.BandW24Read521858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Read521858BWordRead", "RectangularH3.LowDeficit.BAND.BandW24Read521858QWords", "RectangularH3.LowDeficit.BAND.BandW24Read521858Q", "RectangularH3.LowDeficit.BAND.BandW24Read521858RWords", "RectangularH3.LowDeficit.BAND.BandW24Read521858R", "RectangularH3.LowDeficit.BAND.BandW24Read521858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Read521858Packed", "RectangularH3.LowDeficit.BAND.BandW24Read521858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W24OldReader1858", "RectangularH3.LowDeficit.BAND.band91W24OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W24OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W24OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm115/Band91ArmFast1151858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1151858R", "RectangularH3.LowDeficit.BAND.ArmFast1151858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1151858Q", "RectangularH3.LowDeficit.BAND.ArmFast1151858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1151858X", "RectangularH3.LowDeficit.BAND.ArmFast1151858Y", "RectangularH3.LowDeficit.BAND.ArmFast1151858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1151858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1151858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1151858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1151858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1151858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1151858YRead", "_private.Band91ArmFast1151858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1151858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1151858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1151858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1151858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW24Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW24Physical1858A", "RectangularH3.LowDeficit.BAND.BandW24Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW24Physical1858B", "RectangularH3.LowDeficit.BAND.BandW24Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW24Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW24Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW24Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW24Physical1858R", "RectangularH3.LowDeficit.BAND.BandW24Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW24Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW24Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW24Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW24Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm53/Band91ArmFast531858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast531858R", "RectangularH3.LowDeficit.BAND.ArmFast531858Nat", "RectangularH3.LowDeficit.BAND.ArmFast531858Q", "RectangularH3.LowDeficit.BAND.ArmFast531858Quo", "RectangularH3.LowDeficit.BAND.ArmFast531858X", "RectangularH3.LowDeficit.BAND.ArmFast531858Y", "RectangularH3.LowDeficit.BAND.ArmFast531858Weight", "RectangularH3.LowDeficit.BAND.ArmFast531858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858Packed", "RectangularH3.LowDeficit.BAND.ArmFast531858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858XRead", "RectangularH3.LowDeficit.BAND.ArmFast531858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858YRead", "_private.Band91ArmFast531858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast531858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast531858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast531858W", "RectangularH3.LowDeficit.BAND.ArmFast531858Word", "RectangularH3.LowDeficit.BAND.ArmFast531858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast531858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm53/Band91Arm53NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm53Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm53NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast531858NN", "RectangularH3.LowDeficit.BAND.nArm531818", "RectangularH3.LowDeficit.BAND.ArmFast531858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858Free", "RectangularH3.LowDeficit.BAND.ArmFast531858QQ", "RectangularH3.LowDeficit.BAND.ArmFast531858RR", "RectangularH3.LowDeficit.BAND.ArmFast531858U", "RectangularH3.LowDeficit.BAND.ArmFast531858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast531858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858Piv", "RectangularH3.LowDeficit.BAND.ArmFast531858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast531858Rel", "RectangularH3.LowDeficit.BAND.arm53_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm54/Band91ArmFast541858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast541858R", "RectangularH3.LowDeficit.BAND.ArmFast541858Nat", "RectangularH3.LowDeficit.BAND.ArmFast541858Q", "RectangularH3.LowDeficit.BAND.ArmFast541858Quo", "RectangularH3.LowDeficit.BAND.ArmFast541858X", "RectangularH3.LowDeficit.BAND.ArmFast541858Y", "RectangularH3.LowDeficit.BAND.ArmFast541858Weight", "RectangularH3.LowDeficit.BAND.ArmFast541858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858Packed", "RectangularH3.LowDeficit.BAND.ArmFast541858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858XRead", "RectangularH3.LowDeficit.BAND.ArmFast541858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858YRead", "_private.Band91ArmFast541858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast541858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast541858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast541858W", "RectangularH3.LowDeficit.BAND.ArmFast541858Word", "RectangularH3.LowDeficit.BAND.ArmFast541858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast541858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm54/Band91Arm54NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm54Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm54NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast541858NN", "RectangularH3.LowDeficit.BAND.nArm541818", "RectangularH3.LowDeficit.BAND.ArmFast541858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858Free", "RectangularH3.LowDeficit.BAND.ArmFast541858QQ", "RectangularH3.LowDeficit.BAND.ArmFast541858RR", "RectangularH3.LowDeficit.BAND.ArmFast541858U", "RectangularH3.LowDeficit.BAND.ArmFast541858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast541858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858Piv", "RectangularH3.LowDeficit.BAND.ArmFast541858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast541858Rel", "RectangularH3.LowDeficit.BAND.arm54_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW24Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW24Norm1858A", "RectangularH3.LowDeficit.BAND.BandW24Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW24Norm1858B", "RectangularH3.LowDeficit.BAND.BandW24Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW24Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW24Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW24Norm1858R", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW24Norm1858C", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW24Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW24Norm1858L", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW24Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W24CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W24Fresh1858", "RectangularH3.LowDeficit.BAND.band91W24OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W24OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W24Slot1858", "RectangularH3.LowDeficit.BAND.band91W24Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W24Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W24Weight1858", "RectangularH3.LowDeficit.BAND.band91W24V1858", "RectangularH3.LowDeficit.BAND.band91W24VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W24VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W24VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W24VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24VRows01858", "RectangularH3.LowDeficit.BAND.band91W24VExact1858", "RectangularH3.LowDeficit.BAND.band91W24CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W24OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W24Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W24Pick1858", "RectangularH3.LowDeficit.BAND.band91W24Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24Support1858", "RectangularH3.LowDeficit.BAND.band91W24WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W24WeightRead1858"]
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
#print axioms RectangularH3.LowDeficit.BAND.band91W24WeightRead1858._proof_1_1
