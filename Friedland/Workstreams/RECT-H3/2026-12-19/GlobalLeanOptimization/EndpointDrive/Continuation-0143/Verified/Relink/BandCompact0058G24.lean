import BandCompact0058G24PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm123/Band91ArmFast1231858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1231858R", "RectangularH3.LowDeficit.BAND.ArmFast1231858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1231858Q", "RectangularH3.LowDeficit.BAND.ArmFast1231858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1231858X", "RectangularH3.LowDeficit.BAND.ArmFast1231858Y", "RectangularH3.LowDeficit.BAND.ArmFast1231858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1231858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1231858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1231858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1231858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1231858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1231858YRead", "_private.Band91ArmFast1231858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1231858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1231858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1231858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1231858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW32Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW32Physical1858A", "RectangularH3.LowDeficit.BAND.BandW32Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW32Physical1858B", "RectangularH3.LowDeficit.BAND.BandW32Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW32Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW32Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW32Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW32Physical1858R", "RectangularH3.LowDeficit.BAND.BandW32Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW32Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW32Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW32Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW32Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm70/Band91ArmFast701858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast701858R", "RectangularH3.LowDeficit.BAND.ArmFast701858Nat", "RectangularH3.LowDeficit.BAND.ArmFast701858Q", "RectangularH3.LowDeficit.BAND.ArmFast701858Quo", "RectangularH3.LowDeficit.BAND.ArmFast701858X", "RectangularH3.LowDeficit.BAND.ArmFast701858Y", "RectangularH3.LowDeficit.BAND.ArmFast701858Weight", "RectangularH3.LowDeficit.BAND.ArmFast701858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858Packed", "RectangularH3.LowDeficit.BAND.ArmFast701858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858XRead", "RectangularH3.LowDeficit.BAND.ArmFast701858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858YRead", "_private.Band91ArmFast701858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast701858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast701858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast701858W", "RectangularH3.LowDeficit.BAND.ArmFast701858Word", "RectangularH3.LowDeficit.BAND.ArmFast701858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast701858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm70/Band91Arm70NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm70Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm70NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast701858NN", "RectangularH3.LowDeficit.BAND.nArm701818", "RectangularH3.LowDeficit.BAND.ArmFast701858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858Free", "RectangularH3.LowDeficit.BAND.ArmFast701858QQ", "RectangularH3.LowDeficit.BAND.ArmFast701858RR", "RectangularH3.LowDeficit.BAND.ArmFast701858U", "RectangularH3.LowDeficit.BAND.ArmFast701858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast701858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858Piv", "RectangularH3.LowDeficit.BAND.ArmFast701858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast701858Rel", "RectangularH3.LowDeficit.BAND.arm70_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm71/Band91ArmFast711858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast711858R", "RectangularH3.LowDeficit.BAND.ArmFast711858Nat", "RectangularH3.LowDeficit.BAND.ArmFast711858Q", "RectangularH3.LowDeficit.BAND.ArmFast711858Quo", "RectangularH3.LowDeficit.BAND.ArmFast711858X", "RectangularH3.LowDeficit.BAND.ArmFast711858Y", "RectangularH3.LowDeficit.BAND.ArmFast711858Weight", "RectangularH3.LowDeficit.BAND.ArmFast711858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858Packed", "RectangularH3.LowDeficit.BAND.ArmFast711858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858XRead", "RectangularH3.LowDeficit.BAND.ArmFast711858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858YRead", "_private.Band91ArmFast711858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast711858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast711858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast711858W", "RectangularH3.LowDeficit.BAND.ArmFast711858Word", "RectangularH3.LowDeficit.BAND.ArmFast711858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast711858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm71/Band91Arm71NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm71Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm71NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast711858NN", "RectangularH3.LowDeficit.BAND.nArm711818", "RectangularH3.LowDeficit.BAND.ArmFast711858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858Free", "RectangularH3.LowDeficit.BAND.ArmFast711858QQ", "RectangularH3.LowDeficit.BAND.ArmFast711858RR", "RectangularH3.LowDeficit.BAND.ArmFast711858U", "RectangularH3.LowDeficit.BAND.ArmFast711858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast711858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858Piv", "RectangularH3.LowDeficit.BAND.ArmFast711858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast711858Rel", "RectangularH3.LowDeficit.BAND.arm71_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW32Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW32Norm1858A", "RectangularH3.LowDeficit.BAND.BandW32Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW32Norm1858B", "RectangularH3.LowDeficit.BAND.BandW32Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW32Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW32Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW32Norm1858R", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW32Norm1858C", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW32Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW32Norm1858L", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W32CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W32Fresh1858", "RectangularH3.LowDeficit.BAND.band91W32OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W32OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W32Slot1858", "RectangularH3.LowDeficit.BAND.band91W32Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W32Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W32Weight1858", "RectangularH3.LowDeficit.BAND.band91W32V1858", "RectangularH3.LowDeficit.BAND.band91W32VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W32VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W32VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W32VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32VRows01858", "RectangularH3.LowDeficit.BAND.band91W32VExact1858", "RectangularH3.LowDeficit.BAND.band91W32CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W32OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W32Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W32Pick1858", "RectangularH3.LowDeficit.BAND.band91W32Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32Support1858", "RectangularH3.LowDeficit.BAND.band91W32WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW32Kernel1858", "_private.BandW32Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW32Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW32Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W32Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W32Post1858", "RectangularH3.LowDeficit.BAND.band91_window32_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window32_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window32_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window32Carry1858", "RectangularH3.LowDeficit.BAND.band91_window32_actual_carry1858"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window32Carry1858
