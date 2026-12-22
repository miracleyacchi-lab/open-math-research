import BandCompact0058G11
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW13Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW13Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW13Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW13Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm29/Band91ArmFast291858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast291858R", "RectangularH3.LowDeficit.BAND.ArmFast291858Nat", "RectangularH3.LowDeficit.BAND.ArmFast291858Q", "RectangularH3.LowDeficit.BAND.ArmFast291858Quo", "RectangularH3.LowDeficit.BAND.ArmFast291858X", "RectangularH3.LowDeficit.BAND.ArmFast291858Y", "RectangularH3.LowDeficit.BAND.ArmFast291858Weight", "RectangularH3.LowDeficit.BAND.ArmFast291858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858Packed", "RectangularH3.LowDeficit.BAND.ArmFast291858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858XRead", "RectangularH3.LowDeficit.BAND.ArmFast291858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858YRead", "_private.Band91ArmFast291858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast291858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast291858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast291858W", "RectangularH3.LowDeficit.BAND.ArmFast291858Word", "RectangularH3.LowDeficit.BAND.ArmFast291858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast291858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm29/Band91Arm29NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm29Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm29NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast291858NN", "RectangularH3.LowDeficit.BAND.nArm291818", "RectangularH3.LowDeficit.BAND.ArmFast291858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858Free", "RectangularH3.LowDeficit.BAND.ArmFast291858QQ", "RectangularH3.LowDeficit.BAND.ArmFast291858RR", "RectangularH3.LowDeficit.BAND.ArmFast291858U", "RectangularH3.LowDeficit.BAND.ArmFast291858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast291858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858Piv", "RectangularH3.LowDeficit.BAND.ArmFast291858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast291858Rel", "RectangularH3.LowDeficit.BAND.arm29_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm30/Band91ArmFast301858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast301858R", "RectangularH3.LowDeficit.BAND.ArmFast301858Nat", "RectangularH3.LowDeficit.BAND.ArmFast301858Q", "RectangularH3.LowDeficit.BAND.ArmFast301858Quo", "RectangularH3.LowDeficit.BAND.ArmFast301858X", "RectangularH3.LowDeficit.BAND.ArmFast301858Y", "RectangularH3.LowDeficit.BAND.ArmFast301858Weight", "RectangularH3.LowDeficit.BAND.ArmFast301858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858Packed", "RectangularH3.LowDeficit.BAND.ArmFast301858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858XRead", "RectangularH3.LowDeficit.BAND.ArmFast301858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858YRead", "_private.Band91ArmFast301858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast301858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast301858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast301858W", "RectangularH3.LowDeficit.BAND.ArmFast301858Word", "RectangularH3.LowDeficit.BAND.ArmFast301858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast301858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/FastArms/Arm30/Band91Arm30NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm30Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm30NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast301858NN", "RectangularH3.LowDeficit.BAND.nArm301818", "RectangularH3.LowDeficit.BAND.ArmFast301858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858Free", "RectangularH3.LowDeficit.BAND.ArmFast301858QQ", "RectangularH3.LowDeficit.BAND.ArmFast301858RR", "RectangularH3.LowDeficit.BAND.ArmFast301858U", "RectangularH3.LowDeficit.BAND.ArmFast301858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast301858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858Piv", "RectangularH3.LowDeficit.BAND.ArmFast301858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast301858Rel", "RectangularH3.LowDeficit.BAND.arm30_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window13VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W13Fresh1858", "RectangularH3.LowDeficit.BAND.band91W13OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W13OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W13OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W13Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W13Pick1858", "RectangularH3.LowDeficit.BAND.band91W13Slot1858", "RectangularH3.LowDeficit.BAND.band91W13Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13Support1858", "RectangularH3.LowDeficit.BAND.band91W13Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W13Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W13Weight1858", "RectangularH3.LowDeficit.BAND.band91W13V1858", "RectangularH3.LowDeficit.BAND.band91W13WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window13VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W13VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W13VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW13Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW13Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW13Norm1858A", "RectangularH3.LowDeficit.BAND.BandW13Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW13Norm1858B", "RectangularH3.LowDeficit.BAND.BandW13Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW13Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW13Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW13Norm1858R", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW13Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW13Norm1858C", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW13Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW13Norm1858L", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW13Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window13CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W13CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W13VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W13VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W13VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W13VExact1858", "RectangularH3.LowDeficit.BAND.band91W13CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/BandW13Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW13Kernel1858", "_private.BandW13Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW13Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW13Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2113/Windows/Band91Window13Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W13Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W13Post1858", "RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window13Carry1858", "RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858
