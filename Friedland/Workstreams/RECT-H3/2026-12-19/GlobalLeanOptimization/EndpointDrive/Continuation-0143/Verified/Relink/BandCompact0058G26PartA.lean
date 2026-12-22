import BandCompact0058G25
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm75/Band91ArmFast751858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast751858R", "RectangularH3.LowDeficit.BAND.ArmFast751858Nat", "RectangularH3.LowDeficit.BAND.ArmFast751858Q", "RectangularH3.LowDeficit.BAND.ArmFast751858Quo", "RectangularH3.LowDeficit.BAND.ArmFast751858X", "RectangularH3.LowDeficit.BAND.ArmFast751858Y", "RectangularH3.LowDeficit.BAND.ArmFast751858Weight", "RectangularH3.LowDeficit.BAND.ArmFast751858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858Packed", "RectangularH3.LowDeficit.BAND.ArmFast751858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858XRead", "RectangularH3.LowDeficit.BAND.ArmFast751858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858YRead", "_private.Band91ArmFast751858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast751858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast751858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast751858W", "RectangularH3.LowDeficit.BAND.ArmFast751858Word", "RectangularH3.LowDeficit.BAND.ArmFast751858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast751858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm75/Band91Arm75NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm75Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm75NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast751858NN", "RectangularH3.LowDeficit.BAND.nArm751818", "RectangularH3.LowDeficit.BAND.ArmFast751858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858Free", "RectangularH3.LowDeficit.BAND.ArmFast751858QQ", "RectangularH3.LowDeficit.BAND.ArmFast751858RR", "RectangularH3.LowDeficit.BAND.ArmFast751858U", "RectangularH3.LowDeficit.BAND.ArmFast751858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast751858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858Piv", "RectangularH3.LowDeficit.BAND.ArmFast751858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast751858Rel", "RectangularH3.LowDeficit.BAND.arm75_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm76/Band91ArmFast761858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast761858R", "RectangularH3.LowDeficit.BAND.ArmFast761858Nat", "RectangularH3.LowDeficit.BAND.ArmFast761858Q", "RectangularH3.LowDeficit.BAND.ArmFast761858Quo", "RectangularH3.LowDeficit.BAND.ArmFast761858X", "RectangularH3.LowDeficit.BAND.ArmFast761858Y", "RectangularH3.LowDeficit.BAND.ArmFast761858Weight", "RectangularH3.LowDeficit.BAND.ArmFast761858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858Packed", "RectangularH3.LowDeficit.BAND.ArmFast761858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858XRead", "RectangularH3.LowDeficit.BAND.ArmFast761858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858YRead", "_private.Band91ArmFast761858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast761858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast761858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast761858W", "RectangularH3.LowDeficit.BAND.ArmFast761858Word", "RectangularH3.LowDeficit.BAND.ArmFast761858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast761858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm76/Band91Arm76NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm76Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm76NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast761858NN", "RectangularH3.LowDeficit.BAND.nArm761818", "RectangularH3.LowDeficit.BAND.ArmFast761858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858Free", "RectangularH3.LowDeficit.BAND.ArmFast761858QQ", "RectangularH3.LowDeficit.BAND.ArmFast761858RR", "RectangularH3.LowDeficit.BAND.ArmFast761858U", "RectangularH3.LowDeficit.BAND.ArmFast761858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast761858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858Piv", "RectangularH3.LowDeficit.BAND.ArmFast761858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast761858Rel", "RectangularH3.LowDeficit.BAND.arm76_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34Fresh1858", "RectangularH3.LowDeficit.BAND.band91W34OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W34OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W34Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34Pick1858", "RectangularH3.LowDeficit.BAND.band91W34Slot1858", "RectangularH3.LowDeficit.BAND.band91W34Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34Support1858", "RectangularH3.LowDeficit.BAND.band91W34Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W34Weight1858", "RectangularH3.LowDeficit.BAND.band91W34V1858", "RectangularH3.LowDeficit.BAND.band91W34WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW34Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW34Norm1858A", "RectangularH3.LowDeficit.BAND.BandW34Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW34Norm1858B", "RectangularH3.LowDeficit.BAND.BandW34Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW34Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW34Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW34Norm1858R", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW34Norm1858C", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW34Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW34Norm1858L", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW34Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W34VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W34VExact1858", "RectangularH3.LowDeficit.BAND.band91W34CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW34Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW34Kernel1858", "_private.BandW34Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW34Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW34Kernel1858Reconstruct"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW34Kernel1858Reconstruct
