import BandCompact0058G04
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm7/Band91ArmFast71858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast71858R", "RectangularH3.LowDeficit.BAND.ArmFast71858Nat", "RectangularH3.LowDeficit.BAND.ArmFast71858Q", "RectangularH3.LowDeficit.BAND.ArmFast71858Quo", "RectangularH3.LowDeficit.BAND.ArmFast71858X", "RectangularH3.LowDeficit.BAND.ArmFast71858Y", "RectangularH3.LowDeficit.BAND.ArmFast71858Weight", "RectangularH3.LowDeficit.BAND.ArmFast71858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858Packed", "RectangularH3.LowDeficit.BAND.ArmFast71858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858XRead", "RectangularH3.LowDeficit.BAND.ArmFast71858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858YRead", "_private.Band91ArmFast71858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast71858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast71858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast71858W", "RectangularH3.LowDeficit.BAND.ArmFast71858Word", "RectangularH3.LowDeficit.BAND.ArmFast71858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast71858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm7/Band91Arm7NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm7Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm7NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast71858NN", "RectangularH3.LowDeficit.BAND.nArm71818", "RectangularH3.LowDeficit.BAND.ArmFast71858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858Free", "RectangularH3.LowDeficit.BAND.ArmFast71858QQ", "RectangularH3.LowDeficit.BAND.ArmFast71858RR", "RectangularH3.LowDeficit.BAND.ArmFast71858U", "RectangularH3.LowDeficit.BAND.ArmFast71858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast71858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858Piv", "RectangularH3.LowDeficit.BAND.ArmFast71858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast71858Rel", "RectangularH3.LowDeficit.BAND.arm7_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm8/Band91ArmFast81858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast81858R", "RectangularH3.LowDeficit.BAND.ArmFast81858Nat", "RectangularH3.LowDeficit.BAND.ArmFast81858Q", "RectangularH3.LowDeficit.BAND.ArmFast81858Quo", "RectangularH3.LowDeficit.BAND.ArmFast81858X", "RectangularH3.LowDeficit.BAND.ArmFast81858Y", "RectangularH3.LowDeficit.BAND.ArmFast81858Weight", "RectangularH3.LowDeficit.BAND.ArmFast81858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858Packed", "RectangularH3.LowDeficit.BAND.ArmFast81858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858XRead", "RectangularH3.LowDeficit.BAND.ArmFast81858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858YRead", "_private.Band91ArmFast81858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast81858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast81858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast81858W", "RectangularH3.LowDeficit.BAND.ArmFast81858Word", "RectangularH3.LowDeficit.BAND.ArmFast81858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast81858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm8/Band91Arm8NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm8Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm8NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast81858NN", "RectangularH3.LowDeficit.BAND.nArm81818", "RectangularH3.LowDeficit.BAND.ArmFast81858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858Free", "RectangularH3.LowDeficit.BAND.ArmFast81858QQ", "RectangularH3.LowDeficit.BAND.ArmFast81858RR", "RectangularH3.LowDeficit.BAND.ArmFast81858U", "RectangularH3.LowDeficit.BAND.ArmFast81858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast81858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858Piv", "RectangularH3.LowDeficit.BAND.ArmFast81858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast81858Rel", "RectangularH3.LowDeficit.BAND.arm8_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3Fresh1858", "RectangularH3.LowDeficit.BAND.band91W3OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W3OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W3Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3Pick1858", "RectangularH3.LowDeficit.BAND.band91W3Slot1858", "RectangularH3.LowDeficit.BAND.band91W3Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3Support1858", "RectangularH3.LowDeficit.BAND.band91W3Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W3Weight1858", "RectangularH3.LowDeficit.BAND.band91W3V1858", "RectangularH3.LowDeficit.BAND.band91W3WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW3Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW3Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW3Norm1858A", "RectangularH3.LowDeficit.BAND.BandW3Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW3Norm1858B", "RectangularH3.LowDeficit.BAND.BandW3Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW3Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW3Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW3Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW3Norm1858R", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW3Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW3Norm1858C", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW3Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW3Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW3Norm1858L", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW3Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W3VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W3VExact1858", "RectangularH3.LowDeficit.BAND.band91W3CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW3Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW3Kernel1858", "_private.BandW3Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW3Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW3Kernel1858Reconstruct"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW3Kernel1858Reconstruct
