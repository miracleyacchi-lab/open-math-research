import BandCompact0058G12PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Read301858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW14Read301858AWords", "RectangularH3.LowDeficit.BAND.BandW14Read301858A", "RectangularH3.LowDeficit.BAND.BandW14Read301858BWords", "RectangularH3.LowDeficit.BAND.BandW14Read301858B", "RectangularH3.LowDeficit.BAND.BandW14Read301858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Read301858BWordRead", "RectangularH3.LowDeficit.BAND.BandW14Read301858QWords", "RectangularH3.LowDeficit.BAND.BandW14Read301858Q", "RectangularH3.LowDeficit.BAND.BandW14Read301858RWords", "RectangularH3.LowDeficit.BAND.BandW14Read301858R", "RectangularH3.LowDeficit.BAND.BandW14Read301858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Read301858Packed", "RectangularH3.LowDeficit.BAND.BandW14Read301858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window14OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W14OldReader1858", "RectangularH3.LowDeficit.BAND.band91W14OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W14OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W14OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm105/Band91ArmFast1051858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1051858R", "RectangularH3.LowDeficit.BAND.ArmFast1051858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1051858Q", "RectangularH3.LowDeficit.BAND.ArmFast1051858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1051858X", "RectangularH3.LowDeficit.BAND.ArmFast1051858Y", "RectangularH3.LowDeficit.BAND.ArmFast1051858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1051858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1051858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1051858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1051858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1051858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1051858YRead", "_private.Band91ArmFast1051858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1051858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1051858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1051858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1051858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW14Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW14Physical1858A", "RectangularH3.LowDeficit.BAND.BandW14Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW14Physical1858B", "RectangularH3.LowDeficit.BAND.BandW14Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW14Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW14Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW14Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW14Physical1858R", "RectangularH3.LowDeficit.BAND.BandW14Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW14Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW14Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW14Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW14Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm31/Band91ArmFast311858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast311858R", "RectangularH3.LowDeficit.BAND.ArmFast311858Nat", "RectangularH3.LowDeficit.BAND.ArmFast311858Q", "RectangularH3.LowDeficit.BAND.ArmFast311858Quo", "RectangularH3.LowDeficit.BAND.ArmFast311858X", "RectangularH3.LowDeficit.BAND.ArmFast311858Y", "RectangularH3.LowDeficit.BAND.ArmFast311858Weight", "RectangularH3.LowDeficit.BAND.ArmFast311858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858Packed", "RectangularH3.LowDeficit.BAND.ArmFast311858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858XRead", "RectangularH3.LowDeficit.BAND.ArmFast311858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858YRead", "_private.Band91ArmFast311858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast311858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast311858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast311858W", "RectangularH3.LowDeficit.BAND.ArmFast311858Word", "RectangularH3.LowDeficit.BAND.ArmFast311858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast311858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm31/Band91Arm31NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm31Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm31NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast311858NN", "RectangularH3.LowDeficit.BAND.nArm311818", "RectangularH3.LowDeficit.BAND.ArmFast311858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858Free", "RectangularH3.LowDeficit.BAND.ArmFast311858QQ", "RectangularH3.LowDeficit.BAND.ArmFast311858RR", "RectangularH3.LowDeficit.BAND.ArmFast311858U", "RectangularH3.LowDeficit.BAND.ArmFast311858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast311858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858Piv", "RectangularH3.LowDeficit.BAND.ArmFast311858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast311858Rel", "RectangularH3.LowDeficit.BAND.arm31_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm32/Band91ArmFast321858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast321858R", "RectangularH3.LowDeficit.BAND.ArmFast321858Nat", "RectangularH3.LowDeficit.BAND.ArmFast321858Q", "RectangularH3.LowDeficit.BAND.ArmFast321858Quo", "RectangularH3.LowDeficit.BAND.ArmFast321858X", "RectangularH3.LowDeficit.BAND.ArmFast321858Y", "RectangularH3.LowDeficit.BAND.ArmFast321858Weight", "RectangularH3.LowDeficit.BAND.ArmFast321858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858Packed", "RectangularH3.LowDeficit.BAND.ArmFast321858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858XRead", "RectangularH3.LowDeficit.BAND.ArmFast321858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858YRead", "_private.Band91ArmFast321858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast321858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast321858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast321858W", "RectangularH3.LowDeficit.BAND.ArmFast321858Word", "RectangularH3.LowDeficit.BAND.ArmFast321858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast321858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm32/Band91Arm32NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm32Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm32NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast321858NN", "RectangularH3.LowDeficit.BAND.nArm321818", "RectangularH3.LowDeficit.BAND.ArmFast321858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858Free", "RectangularH3.LowDeficit.BAND.ArmFast321858QQ", "RectangularH3.LowDeficit.BAND.ArmFast321858RR", "RectangularH3.LowDeficit.BAND.ArmFast321858U", "RectangularH3.LowDeficit.BAND.ArmFast321858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast321858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858Piv", "RectangularH3.LowDeficit.BAND.ArmFast321858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast321858Rel", "RectangularH3.LowDeficit.BAND.arm32_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window14VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W14Fresh1858", "RectangularH3.LowDeficit.BAND.band91W14OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W14OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W14OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W14Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W14Pick1858", "RectangularH3.LowDeficit.BAND.band91W14Slot1858", "RectangularH3.LowDeficit.BAND.band91W14Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14Support1858", "RectangularH3.LowDeficit.BAND.band91W14Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W14Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W14Weight1858", "RectangularH3.LowDeficit.BAND.band91W14V1858", "RectangularH3.LowDeficit.BAND.band91W14WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window14VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W14VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W14VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW14Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW14Norm1858A", "RectangularH3.LowDeficit.BAND.BandW14Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW14Norm1858B", "RectangularH3.LowDeficit.BAND.BandW14Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW14Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW14Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW14Norm1858R", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW14Norm1858Packed._proof_1_1
