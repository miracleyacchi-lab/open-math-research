import BandCompact0058G23
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW31Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW31Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW31Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm68/Band91ArmFast681858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast681858R", "RectangularH3.LowDeficit.BAND.ArmFast681858Nat", "RectangularH3.LowDeficit.BAND.ArmFast681858Q", "RectangularH3.LowDeficit.BAND.ArmFast681858Quo", "RectangularH3.LowDeficit.BAND.ArmFast681858X", "RectangularH3.LowDeficit.BAND.ArmFast681858Y", "RectangularH3.LowDeficit.BAND.ArmFast681858Weight", "RectangularH3.LowDeficit.BAND.ArmFast681858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858Packed", "RectangularH3.LowDeficit.BAND.ArmFast681858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858XRead", "RectangularH3.LowDeficit.BAND.ArmFast681858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858YRead", "_private.Band91ArmFast681858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast681858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast681858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast681858W", "RectangularH3.LowDeficit.BAND.ArmFast681858Word", "RectangularH3.LowDeficit.BAND.ArmFast681858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast681858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm68/Band91Arm68NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm68Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm68NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast681858NN", "RectangularH3.LowDeficit.BAND.nArm681818", "RectangularH3.LowDeficit.BAND.ArmFast681858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858Free", "RectangularH3.LowDeficit.BAND.ArmFast681858QQ", "RectangularH3.LowDeficit.BAND.ArmFast681858RR", "RectangularH3.LowDeficit.BAND.ArmFast681858U", "RectangularH3.LowDeficit.BAND.ArmFast681858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast681858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858Piv", "RectangularH3.LowDeficit.BAND.ArmFast681858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast681858Rel", "RectangularH3.LowDeficit.BAND.arm68_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm69/Band91ArmFast691858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast691858R", "RectangularH3.LowDeficit.BAND.ArmFast691858Nat", "RectangularH3.LowDeficit.BAND.ArmFast691858Q", "RectangularH3.LowDeficit.BAND.ArmFast691858Quo", "RectangularH3.LowDeficit.BAND.ArmFast691858X", "RectangularH3.LowDeficit.BAND.ArmFast691858Y", "RectangularH3.LowDeficit.BAND.ArmFast691858Weight", "RectangularH3.LowDeficit.BAND.ArmFast691858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858Packed", "RectangularH3.LowDeficit.BAND.ArmFast691858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858XRead", "RectangularH3.LowDeficit.BAND.ArmFast691858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858YRead", "_private.Band91ArmFast691858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast691858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast691858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast691858W", "RectangularH3.LowDeficit.BAND.ArmFast691858Word", "RectangularH3.LowDeficit.BAND.ArmFast691858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast691858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm69/Band91Arm69NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm69Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm69NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast691858NN", "RectangularH3.LowDeficit.BAND.nArm691818", "RectangularH3.LowDeficit.BAND.ArmFast691858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858Free", "RectangularH3.LowDeficit.BAND.ArmFast691858QQ", "RectangularH3.LowDeficit.BAND.ArmFast691858RR", "RectangularH3.LowDeficit.BAND.ArmFast691858U", "RectangularH3.LowDeficit.BAND.ArmFast691858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast691858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858Piv", "RectangularH3.LowDeficit.BAND.ArmFast691858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast691858Rel", "RectangularH3.LowDeficit.BAND.arm69_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW31Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW31Norm1858A", "RectangularH3.LowDeficit.BAND.BandW31Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW31Norm1858B", "RectangularH3.LowDeficit.BAND.BandW31Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW31Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW31Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW31Norm1858R", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW31Norm1858C", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW31Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW31Norm1858L", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW31Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W31CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W31Fresh1858", "RectangularH3.LowDeficit.BAND.band91W31OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W31OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W31Slot1858", "RectangularH3.LowDeficit.BAND.band91W31Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W31Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W31Weight1858", "RectangularH3.LowDeficit.BAND.band91W31V1858", "RectangularH3.LowDeficit.BAND.band91W31VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W31VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W31VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W31VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31VRows01858", "RectangularH3.LowDeficit.BAND.band91W31VExact1858", "RectangularH3.LowDeficit.BAND.band91W31CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W31OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W31Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W31Pick1858", "RectangularH3.LowDeficit.BAND.band91W31Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31Support1858", "RectangularH3.LowDeficit.BAND.band91W31WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W31WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW31Kernel1858", "_private.BandW31Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW31Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW31Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W31Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W31Post1858", "RectangularH3.LowDeficit.BAND.band91_window31_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window31_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window31_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window31Carry1858", "RectangularH3.LowDeficit.BAND.band91_window31_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Read691858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW32Read691858AWords", "RectangularH3.LowDeficit.BAND.BandW32Read691858A", "RectangularH3.LowDeficit.BAND.BandW32Read691858BWords", "RectangularH3.LowDeficit.BAND.BandW32Read691858B", "RectangularH3.LowDeficit.BAND.BandW32Read691858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Read691858BWordRead", "RectangularH3.LowDeficit.BAND.BandW32Read691858QWords", "RectangularH3.LowDeficit.BAND.BandW32Read691858Q", "RectangularH3.LowDeficit.BAND.BandW32Read691858RWords", "RectangularH3.LowDeficit.BAND.BandW32Read691858R", "RectangularH3.LowDeficit.BAND.BandW32Read691858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW32Read691858Packed", "RectangularH3.LowDeficit.BAND.BandW32Read691858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W32OldReader1858", "RectangularH3.LowDeficit.BAND.band91W32OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W32OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W32OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W32OldReader1858Actual"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91W32OldReader1858Actual
