import BandCompact0058G23PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm66/Band91Arm66NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm66Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm66NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast661858NN", "RectangularH3.LowDeficit.BAND.nArm661818", "RectangularH3.LowDeficit.BAND.ArmFast661858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858Free", "RectangularH3.LowDeficit.BAND.ArmFast661858QQ", "RectangularH3.LowDeficit.BAND.ArmFast661858RR", "RectangularH3.LowDeficit.BAND.ArmFast661858U", "RectangularH3.LowDeficit.BAND.ArmFast661858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast661858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858Piv", "RectangularH3.LowDeficit.BAND.ArmFast661858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast661858Rel", "RectangularH3.LowDeficit.BAND.arm66_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm67/Band91ArmFast671858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast671858R", "RectangularH3.LowDeficit.BAND.ArmFast671858Nat", "RectangularH3.LowDeficit.BAND.ArmFast671858Q", "RectangularH3.LowDeficit.BAND.ArmFast671858Quo", "RectangularH3.LowDeficit.BAND.ArmFast671858X", "RectangularH3.LowDeficit.BAND.ArmFast671858Y", "RectangularH3.LowDeficit.BAND.ArmFast671858Weight", "RectangularH3.LowDeficit.BAND.ArmFast671858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858Packed", "RectangularH3.LowDeficit.BAND.ArmFast671858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858XRead", "RectangularH3.LowDeficit.BAND.ArmFast671858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858YRead", "_private.Band91ArmFast671858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast671858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast671858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast671858W", "RectangularH3.LowDeficit.BAND.ArmFast671858Word", "RectangularH3.LowDeficit.BAND.ArmFast671858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast671858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm67/Band91Arm67NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm67Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm67NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast671858NN", "RectangularH3.LowDeficit.BAND.nArm671818", "RectangularH3.LowDeficit.BAND.ArmFast671858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858Free", "RectangularH3.LowDeficit.BAND.ArmFast671858QQ", "RectangularH3.LowDeficit.BAND.ArmFast671858RR", "RectangularH3.LowDeficit.BAND.ArmFast671858U", "RectangularH3.LowDeficit.BAND.ArmFast671858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast671858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858Piv", "RectangularH3.LowDeficit.BAND.ArmFast671858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast671858Rel", "RectangularH3.LowDeficit.BAND.arm67_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW30Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW30Norm1858A", "RectangularH3.LowDeficit.BAND.BandW30Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW30Norm1858B", "RectangularH3.LowDeficit.BAND.BandW30Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW30Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW30Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW30Norm1858R", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW30Norm1858C", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW30Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW30Norm1858L", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW30Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W30CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W30Fresh1858", "RectangularH3.LowDeficit.BAND.band91W30OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W30OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W30Slot1858", "RectangularH3.LowDeficit.BAND.band91W30Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W30Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W30Weight1858", "RectangularH3.LowDeficit.BAND.band91W30V1858", "RectangularH3.LowDeficit.BAND.band91W30VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W30VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W30VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W30VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30VRows01858", "RectangularH3.LowDeficit.BAND.band91W30VExact1858", "RectangularH3.LowDeficit.BAND.band91W30CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W30OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W30Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W30Pick1858", "RectangularH3.LowDeficit.BAND.band91W30Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30Support1858", "RectangularH3.LowDeficit.BAND.band91W30WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W30WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW30Kernel1858", "_private.BandW30Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW30Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW30Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W30Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W30Post1858", "RectangularH3.LowDeficit.BAND.band91_window30_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window30_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window30_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window30Carry1858", "RectangularH3.LowDeficit.BAND.band91_window30_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Read671858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW31Read671858AWords", "RectangularH3.LowDeficit.BAND.BandW31Read671858A", "RectangularH3.LowDeficit.BAND.BandW31Read671858BWords", "RectangularH3.LowDeficit.BAND.BandW31Read671858B", "RectangularH3.LowDeficit.BAND.BandW31Read671858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Read671858BWordRead", "RectangularH3.LowDeficit.BAND.BandW31Read671858QWords", "RectangularH3.LowDeficit.BAND.BandW31Read671858Q", "RectangularH3.LowDeficit.BAND.BandW31Read671858RWords", "RectangularH3.LowDeficit.BAND.BandW31Read671858R", "RectangularH3.LowDeficit.BAND.BandW31Read671858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Read671858Packed", "RectangularH3.LowDeficit.BAND.BandW31Read671858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W31OldReader1858", "RectangularH3.LowDeficit.BAND.band91W31OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W31OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W31OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm122/Band91ArmFast1221858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1221858R", "RectangularH3.LowDeficit.BAND.ArmFast1221858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1221858Q", "RectangularH3.LowDeficit.BAND.ArmFast1221858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1221858X", "RectangularH3.LowDeficit.BAND.ArmFast1221858Y", "RectangularH3.LowDeficit.BAND.ArmFast1221858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1221858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1221858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1221858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1221858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1221858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1221858YRead", "_private.Band91ArmFast1221858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1221858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1221858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1221858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1221858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW31Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW31Physical1858A", "RectangularH3.LowDeficit.BAND.BandW31Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW31Physical1858B", "RectangularH3.LowDeficit.BAND.BandW31Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW31Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW31Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW31Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW31Physical1858R", "RectangularH3.LowDeficit.BAND.BandW31Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW31Physical1858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW31Physical1858Packed._proof_1_1
