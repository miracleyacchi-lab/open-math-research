import BandCompact0058G14PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window16CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W16CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W16VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W16VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W16VExact1858", "RectangularH3.LowDeficit.BAND.band91W16CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW16Kernel1858", "_private.BandW16Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW16Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW16Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window16Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W16Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W16Post1858", "RectangularH3.LowDeficit.BAND.band91_window16_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window16_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window16_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window16Carry1858", "RectangularH3.LowDeficit.BAND.band91_window16_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Read371858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW17Read371858AWords", "RectangularH3.LowDeficit.BAND.BandW17Read371858A", "RectangularH3.LowDeficit.BAND.BandW17Read371858BWords", "RectangularH3.LowDeficit.BAND.BandW17Read371858B", "RectangularH3.LowDeficit.BAND.BandW17Read371858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Read371858BWordRead", "RectangularH3.LowDeficit.BAND.BandW17Read371858QWords", "RectangularH3.LowDeficit.BAND.BandW17Read371858Q", "RectangularH3.LowDeficit.BAND.BandW17Read371858RWords", "RectangularH3.LowDeficit.BAND.BandW17Read371858R", "RectangularH3.LowDeficit.BAND.BandW17Read371858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Read371858Packed", "RectangularH3.LowDeficit.BAND.BandW17Read371858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window17OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W17OldReader1858", "RectangularH3.LowDeficit.BAND.band91W17OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W17OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W17OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W17OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm108/Band91ArmFast1081858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1081858R", "RectangularH3.LowDeficit.BAND.ArmFast1081858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1081858Q", "RectangularH3.LowDeficit.BAND.ArmFast1081858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1081858X", "RectangularH3.LowDeficit.BAND.ArmFast1081858Y", "RectangularH3.LowDeficit.BAND.ArmFast1081858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1081858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1081858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1081858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1081858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1081858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1081858YRead", "_private.Band91ArmFast1081858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1081858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1081858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1081858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1081858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW17Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW17Physical1858A", "RectangularH3.LowDeficit.BAND.BandW17Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW17Physical1858B", "RectangularH3.LowDeficit.BAND.BandW17Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW17Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW17Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW17Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW17Physical1858R", "RectangularH3.LowDeficit.BAND.BandW17Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW17Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW17Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW17Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW17Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW17Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW17Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm38/Band91ArmFast381858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast381858R", "RectangularH3.LowDeficit.BAND.ArmFast381858Nat", "RectangularH3.LowDeficit.BAND.ArmFast381858Q", "RectangularH3.LowDeficit.BAND.ArmFast381858Quo", "RectangularH3.LowDeficit.BAND.ArmFast381858X", "RectangularH3.LowDeficit.BAND.ArmFast381858Y", "RectangularH3.LowDeficit.BAND.ArmFast381858Weight", "RectangularH3.LowDeficit.BAND.ArmFast381858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858Packed", "RectangularH3.LowDeficit.BAND.ArmFast381858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858XRead", "RectangularH3.LowDeficit.BAND.ArmFast381858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858YRead", "_private.Band91ArmFast381858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast381858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast381858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast381858W", "RectangularH3.LowDeficit.BAND.ArmFast381858Word", "RectangularH3.LowDeficit.BAND.ArmFast381858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast381858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm38/Band91Arm38NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm38Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm38NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast381858NN", "RectangularH3.LowDeficit.BAND.nArm381818", "RectangularH3.LowDeficit.BAND.ArmFast381858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858Free", "RectangularH3.LowDeficit.BAND.ArmFast381858QQ", "RectangularH3.LowDeficit.BAND.ArmFast381858RR", "RectangularH3.LowDeficit.BAND.ArmFast381858U", "RectangularH3.LowDeficit.BAND.ArmFast381858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast381858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858Piv", "RectangularH3.LowDeficit.BAND.ArmFast381858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast381858Rel", "RectangularH3.LowDeficit.BAND.arm38_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm39/Band91ArmFast391858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast391858R", "RectangularH3.LowDeficit.BAND.ArmFast391858Nat", "RectangularH3.LowDeficit.BAND.ArmFast391858Q", "RectangularH3.LowDeficit.BAND.ArmFast391858Quo", "RectangularH3.LowDeficit.BAND.ArmFast391858X", "RectangularH3.LowDeficit.BAND.ArmFast391858Y", "RectangularH3.LowDeficit.BAND.ArmFast391858Weight", "RectangularH3.LowDeficit.BAND.ArmFast391858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858Packed", "RectangularH3.LowDeficit.BAND.ArmFast391858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858XRead", "RectangularH3.LowDeficit.BAND.ArmFast391858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858YRead", "_private.Band91ArmFast391858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast391858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast391858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast391858W", "RectangularH3.LowDeficit.BAND.ArmFast391858Word", "RectangularH3.LowDeficit.BAND.ArmFast391858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast391858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm39/Band91Arm39NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm39Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm39NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast391858NN", "RectangularH3.LowDeficit.BAND.nArm391818", "RectangularH3.LowDeficit.BAND.ArmFast391858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858Free", "RectangularH3.LowDeficit.BAND.ArmFast391858QQ", "RectangularH3.LowDeficit.BAND.ArmFast391858RR", "RectangularH3.LowDeficit.BAND.ArmFast391858U", "RectangularH3.LowDeficit.BAND.ArmFast391858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast391858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858Piv", "RectangularH3.LowDeficit.BAND.ArmFast391858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast391858Rel", "RectangularH3.LowDeficit.BAND.arm39_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm39NativeKernel1818
