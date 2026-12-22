import BandCompact0058G12
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW14Norm1858C", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW14Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW14Norm1858L", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW14Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window14CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W14CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W14VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W14VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W14VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W14VExact1858", "RectangularH3.LowDeficit.BAND.band91W14CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW14Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW14Kernel1858", "_private.BandW14Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW14Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW14Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window14Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W14Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W14Post1858", "RectangularH3.LowDeficit.BAND.band91_window14_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window14_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window14_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window14Carry1858", "RectangularH3.LowDeficit.BAND.band91_window14_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Read321858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW15Read321858AWords", "RectangularH3.LowDeficit.BAND.BandW15Read321858A", "RectangularH3.LowDeficit.BAND.BandW15Read321858BWords", "RectangularH3.LowDeficit.BAND.BandW15Read321858B", "RectangularH3.LowDeficit.BAND.BandW15Read321858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Read321858BWordRead", "RectangularH3.LowDeficit.BAND.BandW15Read321858QWords", "RectangularH3.LowDeficit.BAND.BandW15Read321858Q", "RectangularH3.LowDeficit.BAND.BandW15Read321858RWords", "RectangularH3.LowDeficit.BAND.BandW15Read321858R", "RectangularH3.LowDeficit.BAND.BandW15Read321858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Read321858Packed", "RectangularH3.LowDeficit.BAND.BandW15Read321858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window15OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W15OldReader1858", "RectangularH3.LowDeficit.BAND.band91W15OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W15OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W15OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm106/Band91ArmFast1061858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1061858R", "RectangularH3.LowDeficit.BAND.ArmFast1061858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1061858Q", "RectangularH3.LowDeficit.BAND.ArmFast1061858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1061858X", "RectangularH3.LowDeficit.BAND.ArmFast1061858Y", "RectangularH3.LowDeficit.BAND.ArmFast1061858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1061858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1061858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1061858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1061858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1061858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1061858YRead", "_private.Band91ArmFast1061858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1061858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1061858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1061858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1061858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW15Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW15Physical1858A", "RectangularH3.LowDeficit.BAND.BandW15Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW15Physical1858B", "RectangularH3.LowDeficit.BAND.BandW15Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW15Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW15Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW15Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW15Physical1858R", "RectangularH3.LowDeficit.BAND.BandW15Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW15Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW15Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW15Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW15Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm33/Band91ArmFast331858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast331858R", "RectangularH3.LowDeficit.BAND.ArmFast331858Nat", "RectangularH3.LowDeficit.BAND.ArmFast331858Q", "RectangularH3.LowDeficit.BAND.ArmFast331858Quo", "RectangularH3.LowDeficit.BAND.ArmFast331858X", "RectangularH3.LowDeficit.BAND.ArmFast331858Y", "RectangularH3.LowDeficit.BAND.ArmFast331858Weight", "RectangularH3.LowDeficit.BAND.ArmFast331858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858Packed", "RectangularH3.LowDeficit.BAND.ArmFast331858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858XRead", "RectangularH3.LowDeficit.BAND.ArmFast331858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858YRead", "_private.Band91ArmFast331858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast331858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast331858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast331858W", "RectangularH3.LowDeficit.BAND.ArmFast331858Word", "RectangularH3.LowDeficit.BAND.ArmFast331858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast331858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm33/Band91Arm33NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm33Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm33NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast331858NN", "RectangularH3.LowDeficit.BAND.nArm331818", "RectangularH3.LowDeficit.BAND.ArmFast331858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858Free", "RectangularH3.LowDeficit.BAND.ArmFast331858QQ", "RectangularH3.LowDeficit.BAND.ArmFast331858RR", "RectangularH3.LowDeficit.BAND.ArmFast331858U", "RectangularH3.LowDeficit.BAND.ArmFast331858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast331858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858Piv", "RectangularH3.LowDeficit.BAND.ArmFast331858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast331858Rel", "RectangularH3.LowDeficit.BAND.arm33_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm34/Band91ArmFast341858PhysicalPackedData2159.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast341858R", "RectangularH3.LowDeficit.BAND.ArmFast341858Nat", "RectangularH3.LowDeficit.BAND.ArmFast341858Q", "RectangularH3.LowDeficit.BAND.ArmFast341858Quo", "RectangularH3.LowDeficit.BAND.ArmFast341858X", "RectangularH3.LowDeficit.BAND.ArmFast341858Y", "RectangularH3.LowDeficit.BAND.ArmFast341858Weight", "RectangularH3.LowDeficit.BAND.ArmFast341858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858Packed", "RectangularH3.LowDeficit.BAND.ArmFast341858W", "RectangularH3.LowDeficit.BAND.ArmFast341858Word", "RectangularH3.LowDeficit.BAND.ArmFast341858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast341858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858XRead", "RectangularH3.LowDeficit.BAND.ArmFast341858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858YRead"]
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

#print axioms RectangularH3.LowDeficit.BAND.ArmFast341858YRead
