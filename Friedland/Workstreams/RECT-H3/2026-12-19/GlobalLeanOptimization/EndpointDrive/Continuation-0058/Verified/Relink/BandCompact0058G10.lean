import BandCompact0058G10PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm24/Band91Arm24NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm24Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm24NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast241858NN", "RectangularH3.LowDeficit.BAND.nArm241818", "RectangularH3.LowDeficit.BAND.ArmFast241858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858Free", "RectangularH3.LowDeficit.BAND.ArmFast241858QQ", "RectangularH3.LowDeficit.BAND.ArmFast241858RR", "RectangularH3.LowDeficit.BAND.ArmFast241858U", "RectangularH3.LowDeficit.BAND.ArmFast241858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast241858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858Piv", "RectangularH3.LowDeficit.BAND.ArmFast241858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast241858Rel", "RectangularH3.LowDeficit.BAND.arm24_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm25/Band91ArmFast251858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast251858R", "RectangularH3.LowDeficit.BAND.ArmFast251858Nat", "RectangularH3.LowDeficit.BAND.ArmFast251858Q", "RectangularH3.LowDeficit.BAND.ArmFast251858Quo", "RectangularH3.LowDeficit.BAND.ArmFast251858X", "RectangularH3.LowDeficit.BAND.ArmFast251858Y", "RectangularH3.LowDeficit.BAND.ArmFast251858Weight", "RectangularH3.LowDeficit.BAND.ArmFast251858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858Packed", "RectangularH3.LowDeficit.BAND.ArmFast251858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858XRead", "RectangularH3.LowDeficit.BAND.ArmFast251858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858YRead", "_private.Band91ArmFast251858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast251858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast251858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast251858W", "RectangularH3.LowDeficit.BAND.ArmFast251858Word", "RectangularH3.LowDeficit.BAND.ArmFast251858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast251858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm25/Band91Arm25NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm25Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm25NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast251858NN", "RectangularH3.LowDeficit.BAND.nArm251818", "RectangularH3.LowDeficit.BAND.ArmFast251858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858Free", "RectangularH3.LowDeficit.BAND.ArmFast251858QQ", "RectangularH3.LowDeficit.BAND.ArmFast251858RR", "RectangularH3.LowDeficit.BAND.ArmFast251858U", "RectangularH3.LowDeficit.BAND.ArmFast251858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast251858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858Piv", "RectangularH3.LowDeficit.BAND.ArmFast251858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast251858Rel", "RectangularH3.LowDeficit.BAND.arm25_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm26/Band91ArmFast261858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast261858R", "RectangularH3.LowDeficit.BAND.ArmFast261858Nat", "RectangularH3.LowDeficit.BAND.ArmFast261858Q", "RectangularH3.LowDeficit.BAND.ArmFast261858Quo", "RectangularH3.LowDeficit.BAND.ArmFast261858X", "RectangularH3.LowDeficit.BAND.ArmFast261858Y", "RectangularH3.LowDeficit.BAND.ArmFast261858Weight", "RectangularH3.LowDeficit.BAND.ArmFast261858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858Packed", "RectangularH3.LowDeficit.BAND.ArmFast261858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858XRead", "RectangularH3.LowDeficit.BAND.ArmFast261858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858YRead", "_private.Band91ArmFast261858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast261858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast261858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast261858W", "RectangularH3.LowDeficit.BAND.ArmFast261858Word", "RectangularH3.LowDeficit.BAND.ArmFast261858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast261858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/FastArms/Arm26/Band91Arm26NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm26Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm26NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast261858NN", "RectangularH3.LowDeficit.BAND.nArm261818", "RectangularH3.LowDeficit.BAND.ArmFast261858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858Free", "RectangularH3.LowDeficit.BAND.ArmFast261858QQ", "RectangularH3.LowDeficit.BAND.ArmFast261858RR", "RectangularH3.LowDeficit.BAND.ArmFast261858U", "RectangularH3.LowDeficit.BAND.ArmFast261858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast261858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858Piv", "RectangularH3.LowDeficit.BAND.ArmFast261858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast261858Rel", "RectangularH3.LowDeficit.BAND.arm26_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11Fresh1858", "RectangularH3.LowDeficit.BAND.band91W11OldReader1858", "RectangularH3.LowDeficit.BAND.band91W11OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W11OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W11Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11Pick1858", "RectangularH3.LowDeficit.BAND.band91W11Slot1858", "RectangularH3.LowDeficit.BAND.band91W11Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11Support1858", "RectangularH3.LowDeficit.BAND.band91W11Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W11Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W11Weight1858", "RectangularH3.LowDeficit.BAND.band91W11V1858", "RectangularH3.LowDeficit.BAND.band91W11WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11VRows121858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11VRows241858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11VRows241858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/BandW11Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW11Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW11Norm1858A", "RectangularH3.LowDeficit.BAND.BandW11Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW11Norm1858B", "RectangularH3.LowDeficit.BAND.BandW11Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW11Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW11Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW11Norm1858R", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/BandW11Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW11Norm1858C", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW11Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW11Norm1858L", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW11Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_8", "RectangularH3.LowDeficit.BAND.band91W11VExact1858", "RectangularH3.LowDeficit.BAND.band91W11CPhysical1858"]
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
#print axioms RectangularH3.LowDeficit.BAND.band91W11VExact1858._proof_1_8
