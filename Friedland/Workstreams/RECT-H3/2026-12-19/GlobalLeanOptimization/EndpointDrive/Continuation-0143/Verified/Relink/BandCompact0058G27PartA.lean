import BandCompact0058G26
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window35CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W35CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W35Fresh1858", "RectangularH3.LowDeficit.BAND.band91W35OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W35OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W35Slot1858", "RectangularH3.LowDeficit.BAND.band91W35Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W35Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W35Weight1858", "RectangularH3.LowDeficit.BAND.band91W35V1858", "RectangularH3.LowDeficit.BAND.band91W35VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W35VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W35VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W35VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35VRows01858", "RectangularH3.LowDeficit.BAND.band91W35VExact1858", "RectangularH3.LowDeficit.BAND.band91W35CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W35OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W35Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W35Pick1858", "RectangularH3.LowDeficit.BAND.band91W35Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35Support1858", "RectangularH3.LowDeficit.BAND.band91W35WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW35Kernel1858", "_private.BandW35Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW35Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW35Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window35Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W35Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W35Post1858", "RectangularH3.LowDeficit.BAND.band91_window35_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window35_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window35_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window35Carry1858", "RectangularH3.LowDeficit.BAND.band91_window35_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Read781858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW36Read781858AWords", "RectangularH3.LowDeficit.BAND.BandW36Read781858A", "RectangularH3.LowDeficit.BAND.BandW36Read781858BWords", "RectangularH3.LowDeficit.BAND.BandW36Read781858B", "RectangularH3.LowDeficit.BAND.BandW36Read781858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Read781858BWordRead", "RectangularH3.LowDeficit.BAND.BandW36Read781858QWords", "RectangularH3.LowDeficit.BAND.BandW36Read781858Q", "RectangularH3.LowDeficit.BAND.BandW36Read781858RWords", "RectangularH3.LowDeficit.BAND.BandW36Read781858R", "RectangularH3.LowDeficit.BAND.BandW36Read781858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Read781858Packed", "RectangularH3.LowDeficit.BAND.BandW36Read781858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window36OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W36OldReader1858", "RectangularH3.LowDeficit.BAND.band91W36OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W36OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W36OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm127/Band91ArmFast1271858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1271858R", "RectangularH3.LowDeficit.BAND.ArmFast1271858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1271858Q", "RectangularH3.LowDeficit.BAND.ArmFast1271858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1271858X", "RectangularH3.LowDeficit.BAND.ArmFast1271858Y", "RectangularH3.LowDeficit.BAND.ArmFast1271858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1271858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1271858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1271858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1271858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1271858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1271858YRead", "_private.Band91ArmFast1271858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1271858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1271858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1271858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1271858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW36Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW36Physical1858A", "RectangularH3.LowDeficit.BAND.BandW36Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW36Physical1858B", "RectangularH3.LowDeficit.BAND.BandW36Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW36Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW36Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW36Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW36Physical1858R", "RectangularH3.LowDeficit.BAND.BandW36Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW36Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW36Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW36Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW36Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm79/Band91ArmFast791858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast791858R", "RectangularH3.LowDeficit.BAND.ArmFast791858Nat", "RectangularH3.LowDeficit.BAND.ArmFast791858Q", "RectangularH3.LowDeficit.BAND.ArmFast791858Quo", "RectangularH3.LowDeficit.BAND.ArmFast791858X", "RectangularH3.LowDeficit.BAND.ArmFast791858Y", "RectangularH3.LowDeficit.BAND.ArmFast791858Weight", "RectangularH3.LowDeficit.BAND.ArmFast791858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858Packed", "RectangularH3.LowDeficit.BAND.ArmFast791858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858XRead", "RectangularH3.LowDeficit.BAND.ArmFast791858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858YRead", "_private.Band91ArmFast791858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast791858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast791858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast791858W", "RectangularH3.LowDeficit.BAND.ArmFast791858Word", "RectangularH3.LowDeficit.BAND.ArmFast791858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast791858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm79/Band91Arm79NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm79Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm79NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast791858NN", "RectangularH3.LowDeficit.BAND.nArm791818", "RectangularH3.LowDeficit.BAND.ArmFast791858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858Free", "RectangularH3.LowDeficit.BAND.ArmFast791858QQ", "RectangularH3.LowDeficit.BAND.ArmFast791858RR", "RectangularH3.LowDeficit.BAND.ArmFast791858U", "RectangularH3.LowDeficit.BAND.ArmFast791858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast791858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858Piv", "RectangularH3.LowDeficit.BAND.ArmFast791858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast791858Rel", "RectangularH3.LowDeficit.BAND.arm79_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm80/Band91ArmFast801858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast801858R", "RectangularH3.LowDeficit.BAND.ArmFast801858Nat", "RectangularH3.LowDeficit.BAND.ArmFast801858Q", "RectangularH3.LowDeficit.BAND.ArmFast801858Quo", "RectangularH3.LowDeficit.BAND.ArmFast801858X", "RectangularH3.LowDeficit.BAND.ArmFast801858Y", "RectangularH3.LowDeficit.BAND.ArmFast801858Weight", "RectangularH3.LowDeficit.BAND.ArmFast801858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858Packed", "RectangularH3.LowDeficit.BAND.ArmFast801858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858XRead", "RectangularH3.LowDeficit.BAND.ArmFast801858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858YRead", "_private.Band91ArmFast801858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast801858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast801858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast801858W", "RectangularH3.LowDeficit.BAND.ArmFast801858Word", "RectangularH3.LowDeficit.BAND.ArmFast801858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast801858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm80/Band91Arm80NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm80Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm80NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast801858NN", "RectangularH3.LowDeficit.BAND.nArm801818", "RectangularH3.LowDeficit.BAND.ArmFast801858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858Free", "RectangularH3.LowDeficit.BAND.ArmFast801858QQ", "RectangularH3.LowDeficit.BAND.ArmFast801858RR", "RectangularH3.LowDeficit.BAND.ArmFast801858U", "RectangularH3.LowDeficit.BAND.ArmFast801858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast801858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858Piv", "RectangularH3.LowDeficit.BAND.ArmFast801858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast801858Rel", "RectangularH3.LowDeficit.BAND.arm80_kernel_reconstruct1818"]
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

#print axioms RectangularH3.LowDeficit.BAND.arm80_kernel_reconstruct1818
