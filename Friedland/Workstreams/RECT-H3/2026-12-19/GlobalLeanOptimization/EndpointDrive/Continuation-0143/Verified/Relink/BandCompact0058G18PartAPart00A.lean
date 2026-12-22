import BandCompact0058G17
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm113/Band91ArmFast1131858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1131858R", "RectangularH3.LowDeficit.BAND.ArmFast1131858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1131858Q", "RectangularH3.LowDeficit.BAND.ArmFast1131858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1131858X", "RectangularH3.LowDeficit.BAND.ArmFast1131858Y", "RectangularH3.LowDeficit.BAND.ArmFast1131858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1131858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1131858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1131858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858YRead", "_private.Band91ArmFast1131858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1131858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1131858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1131858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1131858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW22Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858A", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858B", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW22Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW22Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858R", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW22Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW22Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW22Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91ArmFast481858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast481858R", "RectangularH3.LowDeficit.BAND.ArmFast481858Nat", "RectangularH3.LowDeficit.BAND.ArmFast481858Q", "RectangularH3.LowDeficit.BAND.ArmFast481858Quo", "RectangularH3.LowDeficit.BAND.ArmFast481858X", "RectangularH3.LowDeficit.BAND.ArmFast481858Y", "RectangularH3.LowDeficit.BAND.ArmFast481858Weight", "RectangularH3.LowDeficit.BAND.ArmFast481858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Packed", "RectangularH3.LowDeficit.BAND.ArmFast481858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858XRead", "RectangularH3.LowDeficit.BAND.ArmFast481858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858YRead", "_private.Band91ArmFast481858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast481858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast481858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast481858W", "RectangularH3.LowDeficit.BAND.ArmFast481858Word", "RectangularH3.LowDeficit.BAND.ArmFast481858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast481858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm48Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm48NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast481858NN", "RectangularH3.LowDeficit.BAND.nArm481818", "RectangularH3.LowDeficit.BAND.ArmFast481858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Free", "RectangularH3.LowDeficit.BAND.ArmFast481858QQ", "RectangularH3.LowDeficit.BAND.ArmFast481858RR", "RectangularH3.LowDeficit.BAND.ArmFast481858U", "RectangularH3.LowDeficit.BAND.ArmFast481858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast481858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Piv", "RectangularH3.LowDeficit.BAND.ArmFast481858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Rel", "RectangularH3.LowDeficit.BAND.arm48_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm49/Band91ArmFast491858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast491858R", "RectangularH3.LowDeficit.BAND.ArmFast491858Nat", "RectangularH3.LowDeficit.BAND.ArmFast491858Q", "RectangularH3.LowDeficit.BAND.ArmFast491858Quo", "RectangularH3.LowDeficit.BAND.ArmFast491858X", "RectangularH3.LowDeficit.BAND.ArmFast491858Y", "RectangularH3.LowDeficit.BAND.ArmFast491858Weight", "RectangularH3.LowDeficit.BAND.ArmFast491858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Packed", "RectangularH3.LowDeficit.BAND.ArmFast491858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858XRead", "RectangularH3.LowDeficit.BAND.ArmFast491858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858YRead", "_private.Band91ArmFast491858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast491858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast491858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast491858W", "RectangularH3.LowDeficit.BAND.ArmFast491858Word", "RectangularH3.LowDeficit.BAND.ArmFast491858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast491858AllPackedReads"]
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

#print axioms RectangularH3.LowDeficit.BAND.ArmFast491858AllPackedReads
