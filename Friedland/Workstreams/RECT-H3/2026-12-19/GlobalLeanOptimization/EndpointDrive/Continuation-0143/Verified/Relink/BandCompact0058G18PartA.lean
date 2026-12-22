import BandCompact0058G18PartAPart00A
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm49/Band91Arm49NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm49Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm49NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast491858NN", "RectangularH3.LowDeficit.BAND.nArm491818", "RectangularH3.LowDeficit.BAND.ArmFast491858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Free", "RectangularH3.LowDeficit.BAND.ArmFast491858QQ", "RectangularH3.LowDeficit.BAND.ArmFast491858RR", "RectangularH3.LowDeficit.BAND.ArmFast491858U", "RectangularH3.LowDeficit.BAND.ArmFast491858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast491858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Piv", "RectangularH3.LowDeficit.BAND.ArmFast491858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Rel", "RectangularH3.LowDeficit.BAND.arm49_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm50/Band91ArmFast501858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast501858R", "RectangularH3.LowDeficit.BAND.ArmFast501858Nat", "RectangularH3.LowDeficit.BAND.ArmFast501858Q", "RectangularH3.LowDeficit.BAND.ArmFast501858Quo", "RectangularH3.LowDeficit.BAND.ArmFast501858X", "RectangularH3.LowDeficit.BAND.ArmFast501858Y", "RectangularH3.LowDeficit.BAND.ArmFast501858Weight", "RectangularH3.LowDeficit.BAND.ArmFast501858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Packed", "RectangularH3.LowDeficit.BAND.ArmFast501858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858XRead", "RectangularH3.LowDeficit.BAND.ArmFast501858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858YRead", "_private.Band91ArmFast501858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast501858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast501858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast501858W", "RectangularH3.LowDeficit.BAND.ArmFast501858Word", "RectangularH3.LowDeficit.BAND.ArmFast501858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast501858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm50/Band91Arm50NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm50Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm50NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast501858NN", "RectangularH3.LowDeficit.BAND.nArm501818", "RectangularH3.LowDeficit.BAND.ArmFast501858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Free", "RectangularH3.LowDeficit.BAND.ArmFast501858QQ", "RectangularH3.LowDeficit.BAND.ArmFast501858RR", "RectangularH3.LowDeficit.BAND.ArmFast501858U", "RectangularH3.LowDeficit.BAND.ArmFast501858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast501858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Piv", "RectangularH3.LowDeficit.BAND.ArmFast501858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Rel", "RectangularH3.LowDeficit.BAND.arm50_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22Fresh1858", "RectangularH3.LowDeficit.BAND.band91W22OldReader1858", "RectangularH3.LowDeficit.BAND.band91W22OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W22OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W22Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22Pick1858", "RectangularH3.LowDeficit.BAND.band91W22Slot1858", "RectangularH3.LowDeficit.BAND.band91W22Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22Support1858", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W22Weight1858", "RectangularH3.LowDeficit.BAND.band91W22V1858", "RectangularH3.LowDeficit.BAND.band91W22WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W22VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows121858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91W22VRows121858
