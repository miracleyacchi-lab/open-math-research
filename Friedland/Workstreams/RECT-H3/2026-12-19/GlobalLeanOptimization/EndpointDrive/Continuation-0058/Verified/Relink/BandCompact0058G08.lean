import BandCompact0058G08PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm18/Band91ArmFast181858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast181858R", "RectangularH3.LowDeficit.BAND.ArmFast181858Nat", "RectangularH3.LowDeficit.BAND.ArmFast181858Q", "RectangularH3.LowDeficit.BAND.ArmFast181858Quo", "RectangularH3.LowDeficit.BAND.ArmFast181858X", "RectangularH3.LowDeficit.BAND.ArmFast181858Y", "RectangularH3.LowDeficit.BAND.ArmFast181858Weight", "RectangularH3.LowDeficit.BAND.ArmFast181858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858Packed", "RectangularH3.LowDeficit.BAND.ArmFast181858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858XRead", "RectangularH3.LowDeficit.BAND.ArmFast181858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858YRead", "_private.Band91ArmFast181858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast181858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast181858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast181858W", "RectangularH3.LowDeficit.BAND.ArmFast181858Word", "RectangularH3.LowDeficit.BAND.ArmFast181858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast181858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm18/Band91Arm18NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm18Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm18NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast181858NN", "RectangularH3.LowDeficit.BAND.nArm181818", "RectangularH3.LowDeficit.BAND.ArmFast181858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858Free", "RectangularH3.LowDeficit.BAND.ArmFast181858QQ", "RectangularH3.LowDeficit.BAND.ArmFast181858RR", "RectangularH3.LowDeficit.BAND.ArmFast181858U", "RectangularH3.LowDeficit.BAND.ArmFast181858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast181858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858Piv", "RectangularH3.LowDeficit.BAND.ArmFast181858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast181858Rel", "RectangularH3.LowDeficit.BAND.arm18_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm19/Band91ArmFast191858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast191858R", "RectangularH3.LowDeficit.BAND.ArmFast191858Nat", "RectangularH3.LowDeficit.BAND.ArmFast191858Q", "RectangularH3.LowDeficit.BAND.ArmFast191858Quo", "RectangularH3.LowDeficit.BAND.ArmFast191858X", "RectangularH3.LowDeficit.BAND.ArmFast191858Y", "RectangularH3.LowDeficit.BAND.ArmFast191858Weight", "RectangularH3.LowDeficit.BAND.ArmFast191858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858Packed", "RectangularH3.LowDeficit.BAND.ArmFast191858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858XRead", "RectangularH3.LowDeficit.BAND.ArmFast191858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858YRead", "_private.Band91ArmFast191858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast191858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast191858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast191858W", "RectangularH3.LowDeficit.BAND.ArmFast191858Word", "RectangularH3.LowDeficit.BAND.ArmFast191858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast191858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm19/Band91Arm19NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm19Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm19NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast191858NN", "RectangularH3.LowDeficit.BAND.nArm191818", "RectangularH3.LowDeficit.BAND.ArmFast191858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858Free", "RectangularH3.LowDeficit.BAND.ArmFast191858QQ", "RectangularH3.LowDeficit.BAND.ArmFast191858RR", "RectangularH3.LowDeficit.BAND.ArmFast191858U", "RectangularH3.LowDeficit.BAND.ArmFast191858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast191858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858Piv", "RectangularH3.LowDeficit.BAND.ArmFast191858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast191858Rel", "RectangularH3.LowDeficit.BAND.arm19_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window8VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W8Fresh1858", "RectangularH3.LowDeficit.BAND.band91W8OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W8OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W8OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W8Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W8Pick1858", "RectangularH3.LowDeficit.BAND.band91W8Slot1858", "RectangularH3.LowDeficit.BAND.band91W8Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8Support1858", "RectangularH3.LowDeficit.BAND.band91W8Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W8Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W8Weight1858", "RectangularH3.LowDeficit.BAND.band91W8V1858", "RectangularH3.LowDeficit.BAND.band91W8WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window8VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W8VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W8VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW8Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW8Norm1858A", "RectangularH3.LowDeficit.BAND.BandW8Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW8Norm1858B", "RectangularH3.LowDeficit.BAND.BandW8Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW8Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW8Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW8Norm1858R", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW8Norm1858C", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW8Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW8Norm1858L", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW8Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window8CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W8CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W8VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W8VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W8VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W8VExact1858", "RectangularH3.LowDeficit.BAND.band91W8CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW8Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW8Kernel1858", "_private.BandW8Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW8Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW8Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window8Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W8Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W8Post1858", "RectangularH3.LowDeficit.BAND.band91_window8_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window8_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window8_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window8Carry1858", "RectangularH3.LowDeficit.BAND.band91_window8_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Read191858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW9Read191858AWords", "RectangularH3.LowDeficit.BAND.BandW9Read191858A", "RectangularH3.LowDeficit.BAND.BandW9Read191858BWords", "RectangularH3.LowDeficit.BAND.BandW9Read191858B", "RectangularH3.LowDeficit.BAND.BandW9Read191858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Read191858BWordRead", "RectangularH3.LowDeficit.BAND.BandW9Read191858QWords", "RectangularH3.LowDeficit.BAND.BandW9Read191858Q", "RectangularH3.LowDeficit.BAND.BandW9Read191858RWords", "RectangularH3.LowDeficit.BAND.BandW9Read191858R", "RectangularH3.LowDeficit.BAND.BandW9Read191858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Read191858Packed", "RectangularH3.LowDeficit.BAND.BandW9Read191858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW9Read191858Packed._proof_1_1
