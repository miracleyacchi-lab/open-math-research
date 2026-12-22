import BandCompact0058G27
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm82/Band91ArmFast821858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast821858R", "RectangularH3.LowDeficit.BAND.ArmFast821858Nat", "RectangularH3.LowDeficit.BAND.ArmFast821858Q", "RectangularH3.LowDeficit.BAND.ArmFast821858Quo", "RectangularH3.LowDeficit.BAND.ArmFast821858X", "RectangularH3.LowDeficit.BAND.ArmFast821858Y", "RectangularH3.LowDeficit.BAND.ArmFast821858Weight", "RectangularH3.LowDeficit.BAND.ArmFast821858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858Packed", "RectangularH3.LowDeficit.BAND.ArmFast821858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858XRead", "RectangularH3.LowDeficit.BAND.ArmFast821858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858YRead", "_private.Band91ArmFast821858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast821858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast821858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast821858W", "RectangularH3.LowDeficit.BAND.ArmFast821858Word", "RectangularH3.LowDeficit.BAND.ArmFast821858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast821858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm82/Band91Arm82NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm82Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm82NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast821858NN", "RectangularH3.LowDeficit.BAND.nArm821818", "RectangularH3.LowDeficit.BAND.ArmFast821858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858Free", "RectangularH3.LowDeficit.BAND.ArmFast821858QQ", "RectangularH3.LowDeficit.BAND.ArmFast821858RR", "RectangularH3.LowDeficit.BAND.ArmFast821858U", "RectangularH3.LowDeficit.BAND.ArmFast821858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast821858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858Piv", "RectangularH3.LowDeficit.BAND.ArmFast821858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast821858Rel", "RectangularH3.LowDeficit.BAND.arm82_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW37Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW37Norm1858A", "RectangularH3.LowDeficit.BAND.BandW37Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW37Norm1858B", "RectangularH3.LowDeficit.BAND.BandW37Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW37Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW37Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW37Norm1858R", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW37Norm1858C", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW37Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW37Norm1858L", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window37CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W37CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W37Fresh1858", "RectangularH3.LowDeficit.BAND.band91W37OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W37OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W37Slot1858", "RectangularH3.LowDeficit.BAND.band91W37Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W37Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W37Weight1858", "RectangularH3.LowDeficit.BAND.band91W37V1858", "RectangularH3.LowDeficit.BAND.band91W37VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W37VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W37VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W37VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37VRows01858", "RectangularH3.LowDeficit.BAND.band91W37VExact1858", "RectangularH3.LowDeficit.BAND.band91W37CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W37OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W37Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W37Pick1858", "RectangularH3.LowDeficit.BAND.band91W37Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37Support1858", "RectangularH3.LowDeficit.BAND.band91W37WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW37Kernel1858", "_private.BandW37Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW37Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW37Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window37Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W37Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W37Post1858", "RectangularH3.LowDeficit.BAND.band91_window37_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window37_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window37_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window37Carry1858", "RectangularH3.LowDeficit.BAND.band91_window37_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Read821858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW38Read821858AWords", "RectangularH3.LowDeficit.BAND.BandW38Read821858A", "RectangularH3.LowDeficit.BAND.BandW38Read821858BWords", "RectangularH3.LowDeficit.BAND.BandW38Read821858B", "RectangularH3.LowDeficit.BAND.BandW38Read821858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Read821858BWordRead", "RectangularH3.LowDeficit.BAND.BandW38Read821858QWords", "RectangularH3.LowDeficit.BAND.BandW38Read821858Q", "RectangularH3.LowDeficit.BAND.BandW38Read821858RWords", "RectangularH3.LowDeficit.BAND.BandW38Read821858R", "RectangularH3.LowDeficit.BAND.BandW38Read821858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Read821858Packed", "RectangularH3.LowDeficit.BAND.BandW38Read821858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window38OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W38OldReader1858", "RectangularH3.LowDeficit.BAND.band91W38OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W38OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W38OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm129/Band91ArmFast1291858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1291858R", "RectangularH3.LowDeficit.BAND.ArmFast1291858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1291858Q", "RectangularH3.LowDeficit.BAND.ArmFast1291858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1291858X", "RectangularH3.LowDeficit.BAND.ArmFast1291858Y", "RectangularH3.LowDeficit.BAND.ArmFast1291858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1291858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1291858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1291858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1291858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1291858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1291858YRead", "_private.Band91ArmFast1291858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1291858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1291858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1291858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1291858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW38Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW38Physical1858A", "RectangularH3.LowDeficit.BAND.BandW38Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW38Physical1858B", "RectangularH3.LowDeficit.BAND.BandW38Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW38Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW38Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW38Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW38Physical1858R", "RectangularH3.LowDeficit.BAND.BandW38Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW38Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW38Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW38Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW38Donor1858FastRead"]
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

#print axioms RectangularH3.LowDeficit.BAND.bandW38Donor1858FastRead
