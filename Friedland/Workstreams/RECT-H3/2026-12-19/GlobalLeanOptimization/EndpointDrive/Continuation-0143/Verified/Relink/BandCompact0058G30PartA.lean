import BandCompact0058G29
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm89/Band91ArmFast891858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast891858R", "RectangularH3.LowDeficit.BAND.ArmFast891858Nat", "RectangularH3.LowDeficit.BAND.ArmFast891858Q", "RectangularH3.LowDeficit.BAND.ArmFast891858Quo", "RectangularH3.LowDeficit.BAND.ArmFast891858X", "RectangularH3.LowDeficit.BAND.ArmFast891858Y", "RectangularH3.LowDeficit.BAND.ArmFast891858Weight", "RectangularH3.LowDeficit.BAND.ArmFast891858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858Packed", "RectangularH3.LowDeficit.BAND.ArmFast891858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858XRead", "RectangularH3.LowDeficit.BAND.ArmFast891858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858YRead", "_private.Band91ArmFast891858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast891858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast891858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast891858W", "RectangularH3.LowDeficit.BAND.ArmFast891858Word", "RectangularH3.LowDeficit.BAND.ArmFast891858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast891858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm89/Band91Arm89NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm89Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm89NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast891858NN", "RectangularH3.LowDeficit.BAND.nArm891818", "RectangularH3.LowDeficit.BAND.ArmFast891858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858Free", "RectangularH3.LowDeficit.BAND.ArmFast891858QQ", "RectangularH3.LowDeficit.BAND.ArmFast891858RR", "RectangularH3.LowDeficit.BAND.ArmFast891858U", "RectangularH3.LowDeficit.BAND.ArmFast891858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast891858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858Piv", "RectangularH3.LowDeficit.BAND.ArmFast891858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast891858Rel", "RectangularH3.LowDeficit.BAND.arm89_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW40Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW40Norm1858A", "RectangularH3.LowDeficit.BAND.BandW40Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW40Norm1858B", "RectangularH3.LowDeficit.BAND.BandW40Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW40Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW40Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW40Norm1858R", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW40Norm1858C", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW40Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW40Norm1858L", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window40CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W40CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W40Fresh1858", "RectangularH3.LowDeficit.BAND.band91W40OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W40OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W40Slot1858", "RectangularH3.LowDeficit.BAND.band91W40Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W40Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W40Weight1858", "RectangularH3.LowDeficit.BAND.band91W40V1858", "RectangularH3.LowDeficit.BAND.band91W40VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W40VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W40VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W40VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40VRows01858", "RectangularH3.LowDeficit.BAND.band91W40VExact1858", "RectangularH3.LowDeficit.BAND.band91W40CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W40OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W40Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W40Pick1858", "RectangularH3.LowDeficit.BAND.band91W40Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40Support1858", "RectangularH3.LowDeficit.BAND.band91W40WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW40Kernel1858", "_private.BandW40Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW40Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW40Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window40Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W40Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W40Post1858", "RectangularH3.LowDeficit.BAND.band91_window40_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window40_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window40_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window40Carry1858", "RectangularH3.LowDeficit.BAND.band91_window40_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Read891858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW41Read891858AWords", "RectangularH3.LowDeficit.BAND.BandW41Read891858A", "RectangularH3.LowDeficit.BAND.BandW41Read891858BWords", "RectangularH3.LowDeficit.BAND.BandW41Read891858B", "RectangularH3.LowDeficit.BAND.BandW41Read891858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Read891858BWordRead", "RectangularH3.LowDeficit.BAND.BandW41Read891858QWords", "RectangularH3.LowDeficit.BAND.BandW41Read891858Q", "RectangularH3.LowDeficit.BAND.BandW41Read891858RWords", "RectangularH3.LowDeficit.BAND.BandW41Read891858R", "RectangularH3.LowDeficit.BAND.BandW41Read891858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Read891858Packed", "RectangularH3.LowDeficit.BAND.BandW41Read891858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window41OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W41OldReader1858", "RectangularH3.LowDeficit.BAND.band91W41OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W41OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W41OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm132/Band91ArmFast1321858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1321858R", "RectangularH3.LowDeficit.BAND.ArmFast1321858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1321858Q", "RectangularH3.LowDeficit.BAND.ArmFast1321858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1321858X", "RectangularH3.LowDeficit.BAND.ArmFast1321858Y", "RectangularH3.LowDeficit.BAND.ArmFast1321858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1321858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1321858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1321858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1321858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1321858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1321858YRead", "_private.Band91ArmFast1321858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1321858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1321858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1321858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1321858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW41Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW41Physical1858A", "RectangularH3.LowDeficit.BAND.BandW41Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW41Physical1858B", "RectangularH3.LowDeficit.BAND.BandW41Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW41Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW41Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW41Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW41Physical1858R", "RectangularH3.LowDeficit.BAND.BandW41Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW41Physical1858Exact"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW41Physical1858Exact
