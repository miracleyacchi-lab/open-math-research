import BandCompact0058G25PartAPart00A
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm73/Band91ArmFast731858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast731858R", "RectangularH3.LowDeficit.BAND.ArmFast731858Nat", "RectangularH3.LowDeficit.BAND.ArmFast731858Q", "RectangularH3.LowDeficit.BAND.ArmFast731858Quo", "RectangularH3.LowDeficit.BAND.ArmFast731858X", "RectangularH3.LowDeficit.BAND.ArmFast731858Y", "RectangularH3.LowDeficit.BAND.ArmFast731858Weight", "RectangularH3.LowDeficit.BAND.ArmFast731858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858Packed", "RectangularH3.LowDeficit.BAND.ArmFast731858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858XRead", "RectangularH3.LowDeficit.BAND.ArmFast731858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858YRead", "_private.Band91ArmFast731858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast731858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast731858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast731858W", "RectangularH3.LowDeficit.BAND.ArmFast731858Word", "RectangularH3.LowDeficit.BAND.ArmFast731858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast731858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm73/Band91Arm73NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm73Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm73NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast731858NN", "RectangularH3.LowDeficit.BAND.nArm731818", "RectangularH3.LowDeficit.BAND.ArmFast731858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858Free", "RectangularH3.LowDeficit.BAND.ArmFast731858QQ", "RectangularH3.LowDeficit.BAND.ArmFast731858RR", "RectangularH3.LowDeficit.BAND.ArmFast731858U", "RectangularH3.LowDeficit.BAND.ArmFast731858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast731858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858Piv", "RectangularH3.LowDeficit.BAND.ArmFast731858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast731858Rel", "RectangularH3.LowDeficit.BAND.arm73_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm74/Band91ArmFast741858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast741858R", "RectangularH3.LowDeficit.BAND.ArmFast741858Nat", "RectangularH3.LowDeficit.BAND.ArmFast741858Q", "RectangularH3.LowDeficit.BAND.ArmFast741858Quo", "RectangularH3.LowDeficit.BAND.ArmFast741858X", "RectangularH3.LowDeficit.BAND.ArmFast741858Y", "RectangularH3.LowDeficit.BAND.ArmFast741858Weight", "RectangularH3.LowDeficit.BAND.ArmFast741858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858Packed", "RectangularH3.LowDeficit.BAND.ArmFast741858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858XRead", "RectangularH3.LowDeficit.BAND.ArmFast741858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858YRead", "_private.Band91ArmFast741858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast741858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast741858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast741858W", "RectangularH3.LowDeficit.BAND.ArmFast741858Word", "RectangularH3.LowDeficit.BAND.ArmFast741858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast741858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm74/Band91Arm74NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm74Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm74NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast741858NN", "RectangularH3.LowDeficit.BAND.nArm741818", "RectangularH3.LowDeficit.BAND.ArmFast741858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858Free", "RectangularH3.LowDeficit.BAND.ArmFast741858QQ", "RectangularH3.LowDeficit.BAND.ArmFast741858RR", "RectangularH3.LowDeficit.BAND.ArmFast741858U", "RectangularH3.LowDeficit.BAND.ArmFast741858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast741858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858Piv", "RectangularH3.LowDeficit.BAND.ArmFast741858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast741858Rel", "RectangularH3.LowDeficit.BAND.arm74_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33Fresh1858", "RectangularH3.LowDeficit.BAND.band91W33OldReader1858", "RectangularH3.LowDeficit.BAND.band91W33OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W33OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W33Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33Pick1858", "RectangularH3.LowDeficit.BAND.band91W33Slot1858", "RectangularH3.LowDeficit.BAND.band91W33Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33Support1858", "RectangularH3.LowDeficit.BAND.band91W33Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W33Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W33Weight1858", "RectangularH3.LowDeficit.BAND.band91W33V1858", "RectangularH3.LowDeficit.BAND.band91W33WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window33VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W33VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W33VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W33VRows01858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91W33VRows01858
