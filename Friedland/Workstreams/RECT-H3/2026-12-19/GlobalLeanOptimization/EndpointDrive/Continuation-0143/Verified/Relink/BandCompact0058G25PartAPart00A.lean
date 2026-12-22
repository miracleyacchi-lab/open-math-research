import BandCompact0058G24
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Block3Exit2159.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91_block3_zero_2159._proof_1_1", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Block3Exit2159", "RectangularH3.LowDeficit.BAND.band91_block3_zero_2159"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm124/Band91ArmFast1241858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1241858R", "RectangularH3.LowDeficit.BAND.ArmFast1241858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1241858Q", "RectangularH3.LowDeficit.BAND.ArmFast1241858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1241858X", "RectangularH3.LowDeficit.BAND.ArmFast1241858Y", "RectangularH3.LowDeficit.BAND.ArmFast1241858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1241858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1241858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1241858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1241858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1241858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1241858YRead", "_private.Band91ArmFast1241858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1241858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1241858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1241858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1241858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW33Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW33Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW33Physical1858A", "RectangularH3.LowDeficit.BAND.BandW33Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW33Physical1858B", "RectangularH3.LowDeficit.BAND.BandW33Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW33Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW33Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW33Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW33Physical1858R", "RectangularH3.LowDeficit.BAND.BandW33Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW33Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW33Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW33Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW33Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW33Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW33Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm72/Band91ArmFast721858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast721858R", "RectangularH3.LowDeficit.BAND.ArmFast721858Nat", "RectangularH3.LowDeficit.BAND.ArmFast721858Q", "RectangularH3.LowDeficit.BAND.ArmFast721858Quo", "RectangularH3.LowDeficit.BAND.ArmFast721858X", "RectangularH3.LowDeficit.BAND.ArmFast721858Y", "RectangularH3.LowDeficit.BAND.ArmFast721858Weight", "RectangularH3.LowDeficit.BAND.ArmFast721858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858Packed", "RectangularH3.LowDeficit.BAND.ArmFast721858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858XRead", "RectangularH3.LowDeficit.BAND.ArmFast721858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858YRead", "_private.Band91ArmFast721858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast721858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast721858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast721858W", "RectangularH3.LowDeficit.BAND.ArmFast721858Word", "RectangularH3.LowDeficit.BAND.ArmFast721858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast721858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm72/Band91Arm72NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm72Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm72NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast721858NN", "RectangularH3.LowDeficit.BAND.nArm721818", "RectangularH3.LowDeficit.BAND.ArmFast721858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858Free", "RectangularH3.LowDeficit.BAND.ArmFast721858QQ", "RectangularH3.LowDeficit.BAND.ArmFast721858RR", "RectangularH3.LowDeficit.BAND.ArmFast721858U", "RectangularH3.LowDeficit.BAND.ArmFast721858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast721858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858Piv", "RectangularH3.LowDeficit.BAND.ArmFast721858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast721858Rel", "RectangularH3.LowDeficit.BAND.arm72_kernel_reconstruct1818"]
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

#print axioms RectangularH3.LowDeficit.BAND.arm72_kernel_reconstruct1818
