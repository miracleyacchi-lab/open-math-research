import BandCompact0058G15
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window19OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W19OldReader1858", "RectangularH3.LowDeficit.BAND.band91W19OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W19OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W19OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm110/Band91ArmFast1101858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1101858R", "RectangularH3.LowDeficit.BAND.ArmFast1101858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1101858Q", "RectangularH3.LowDeficit.BAND.ArmFast1101858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1101858X", "RectangularH3.LowDeficit.BAND.ArmFast1101858Y", "RectangularH3.LowDeficit.BAND.ArmFast1101858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1101858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1101858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1101858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1101858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1101858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1101858YRead", "_private.Band91ArmFast1101858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1101858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1101858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1101858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1101858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW19Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW19Physical1858A", "RectangularH3.LowDeficit.BAND.BandW19Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW19Physical1858B", "RectangularH3.LowDeficit.BAND.BandW19Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW19Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW19Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW19Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW19Physical1858R", "RectangularH3.LowDeficit.BAND.BandW19Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW19Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW19Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW19Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW19Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm42/Band91ArmFast421858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast421858R", "RectangularH3.LowDeficit.BAND.ArmFast421858Nat", "RectangularH3.LowDeficit.BAND.ArmFast421858Q", "RectangularH3.LowDeficit.BAND.ArmFast421858Quo", "RectangularH3.LowDeficit.BAND.ArmFast421858X", "RectangularH3.LowDeficit.BAND.ArmFast421858Y", "RectangularH3.LowDeficit.BAND.ArmFast421858Weight", "RectangularH3.LowDeficit.BAND.ArmFast421858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858Packed", "RectangularH3.LowDeficit.BAND.ArmFast421858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858XRead", "RectangularH3.LowDeficit.BAND.ArmFast421858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858YRead", "_private.Band91ArmFast421858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast421858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast421858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast421858W", "RectangularH3.LowDeficit.BAND.ArmFast421858Word", "RectangularH3.LowDeficit.BAND.ArmFast421858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast421858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm42/Band91Arm42NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm42Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm42NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast421858NN", "RectangularH3.LowDeficit.BAND.nArm421818", "RectangularH3.LowDeficit.BAND.ArmFast421858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858Free", "RectangularH3.LowDeficit.BAND.ArmFast421858QQ", "RectangularH3.LowDeficit.BAND.ArmFast421858RR", "RectangularH3.LowDeficit.BAND.ArmFast421858U", "RectangularH3.LowDeficit.BAND.ArmFast421858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast421858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858Piv", "RectangularH3.LowDeficit.BAND.ArmFast421858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast421858Rel", "RectangularH3.LowDeficit.BAND.arm42_kernel_reconstruct1818"]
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

#print axioms RectangularH3.LowDeficit.BAND.arm42_kernel_reconstruct1818
