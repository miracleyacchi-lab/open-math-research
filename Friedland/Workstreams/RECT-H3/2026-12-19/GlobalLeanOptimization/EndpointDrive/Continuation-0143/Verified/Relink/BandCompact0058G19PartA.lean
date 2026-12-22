import BandCompact0058G18
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm51/Band91Arm51NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm51Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm51NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast511858NN", "RectangularH3.LowDeficit.BAND.nArm511818", "RectangularH3.LowDeficit.BAND.ArmFast511858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858Free", "RectangularH3.LowDeficit.BAND.ArmFast511858QQ", "RectangularH3.LowDeficit.BAND.ArmFast511858RR", "RectangularH3.LowDeficit.BAND.ArmFast511858U", "RectangularH3.LowDeficit.BAND.ArmFast511858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast511858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858Piv", "RectangularH3.LowDeficit.BAND.ArmFast511858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast511858Rel", "RectangularH3.LowDeficit.BAND.arm51_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm52/Band91ArmFast521858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast521858R", "RectangularH3.LowDeficit.BAND.ArmFast521858Nat", "RectangularH3.LowDeficit.BAND.ArmFast521858Q", "RectangularH3.LowDeficit.BAND.ArmFast521858Quo", "RectangularH3.LowDeficit.BAND.ArmFast521858X", "RectangularH3.LowDeficit.BAND.ArmFast521858Y", "RectangularH3.LowDeficit.BAND.ArmFast521858Weight", "RectangularH3.LowDeficit.BAND.ArmFast521858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858Packed", "RectangularH3.LowDeficit.BAND.ArmFast521858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858XRead", "RectangularH3.LowDeficit.BAND.ArmFast521858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858YRead", "_private.Band91ArmFast521858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast521858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast521858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast521858W", "RectangularH3.LowDeficit.BAND.ArmFast521858Word", "RectangularH3.LowDeficit.BAND.ArmFast521858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast521858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm52/Band91Arm52NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm52Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm52NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast521858NN", "RectangularH3.LowDeficit.BAND.nArm521818", "RectangularH3.LowDeficit.BAND.ArmFast521858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858Free", "RectangularH3.LowDeficit.BAND.ArmFast521858QQ", "RectangularH3.LowDeficit.BAND.ArmFast521858RR", "RectangularH3.LowDeficit.BAND.ArmFast521858U", "RectangularH3.LowDeficit.BAND.ArmFast521858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast521858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858Piv", "RectangularH3.LowDeficit.BAND.ArmFast521858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast521858Rel", "RectangularH3.LowDeficit.BAND.arm52_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23Fresh1858", "RectangularH3.LowDeficit.BAND.band91W23OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W23OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W23Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23Pick1858", "RectangularH3.LowDeficit.BAND.band91W23Slot1858", "RectangularH3.LowDeficit.BAND.band91W23Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23Support1858", "RectangularH3.LowDeficit.BAND.band91W23Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W23Weight1858", "RectangularH3.LowDeficit.BAND.band91W23V1858", "RectangularH3.LowDeficit.BAND.band91W23WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW23Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858A", "RectangularH3.LowDeficit.BAND.BandW23Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858B", "RectangularH3.LowDeficit.BAND.BandW23Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW23Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW23Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858R", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW23Norm1858C", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW23Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW23Norm1858L", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W23VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W23VExact1858", "RectangularH3.LowDeficit.BAND.band91W23CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW23Kernel1858", "_private.BandW23Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW23Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW23Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W23Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W23Post1858", "RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window23Carry1858", "RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858
