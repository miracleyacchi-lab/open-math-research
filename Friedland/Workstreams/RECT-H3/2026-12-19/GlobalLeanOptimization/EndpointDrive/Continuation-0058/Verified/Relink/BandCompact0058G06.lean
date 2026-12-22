import BandCompact0058G06PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm12/Band91ArmFast121858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast121858R", "RectangularH3.LowDeficit.BAND.ArmFast121858Nat", "RectangularH3.LowDeficit.BAND.ArmFast121858Q", "RectangularH3.LowDeficit.BAND.ArmFast121858Quo", "RectangularH3.LowDeficit.BAND.ArmFast121858X", "RectangularH3.LowDeficit.BAND.ArmFast121858Y", "RectangularH3.LowDeficit.BAND.ArmFast121858Weight", "RectangularH3.LowDeficit.BAND.ArmFast121858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858Packed", "RectangularH3.LowDeficit.BAND.ArmFast121858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858XRead", "RectangularH3.LowDeficit.BAND.ArmFast121858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858YRead", "_private.Band91ArmFast121858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast121858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast121858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast121858W", "RectangularH3.LowDeficit.BAND.ArmFast121858Word", "RectangularH3.LowDeficit.BAND.ArmFast121858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast121858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm12/Band91Arm12NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm12Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm12NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast121858NN", "RectangularH3.LowDeficit.BAND.nArm121818", "RectangularH3.LowDeficit.BAND.ArmFast121858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858Free", "RectangularH3.LowDeficit.BAND.ArmFast121858QQ", "RectangularH3.LowDeficit.BAND.ArmFast121858RR", "RectangularH3.LowDeficit.BAND.ArmFast121858U", "RectangularH3.LowDeficit.BAND.ArmFast121858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast121858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858Piv", "RectangularH3.LowDeficit.BAND.ArmFast121858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast121858Rel", "RectangularH3.LowDeficit.BAND.arm12_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm13/Band91ArmFast131858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast131858R", "RectangularH3.LowDeficit.BAND.ArmFast131858Nat", "RectangularH3.LowDeficit.BAND.ArmFast131858Q", "RectangularH3.LowDeficit.BAND.ArmFast131858Quo", "RectangularH3.LowDeficit.BAND.ArmFast131858X", "RectangularH3.LowDeficit.BAND.ArmFast131858Y", "RectangularH3.LowDeficit.BAND.ArmFast131858Weight", "RectangularH3.LowDeficit.BAND.ArmFast131858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858Packed", "RectangularH3.LowDeficit.BAND.ArmFast131858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858XRead", "RectangularH3.LowDeficit.BAND.ArmFast131858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858YRead", "_private.Band91ArmFast131858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast131858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast131858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast131858W", "RectangularH3.LowDeficit.BAND.ArmFast131858Word", "RectangularH3.LowDeficit.BAND.ArmFast131858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast131858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm13/Band91Arm13NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm13Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm13NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast131858NN", "RectangularH3.LowDeficit.BAND.nArm131818", "RectangularH3.LowDeficit.BAND.ArmFast131858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858Free", "RectangularH3.LowDeficit.BAND.ArmFast131858QQ", "RectangularH3.LowDeficit.BAND.ArmFast131858RR", "RectangularH3.LowDeficit.BAND.ArmFast131858U", "RectangularH3.LowDeficit.BAND.ArmFast131858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast131858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858Piv", "RectangularH3.LowDeficit.BAND.ArmFast131858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast131858Rel", "RectangularH3.LowDeficit.BAND.arm13_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window5VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W5Fresh1858", "RectangularH3.LowDeficit.BAND.band91W5OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W5OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W5OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W5Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W5Pick1858", "RectangularH3.LowDeficit.BAND.band91W5Slot1858", "RectangularH3.LowDeficit.BAND.band91W5Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5Support1858", "RectangularH3.LowDeficit.BAND.band91W5Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W5Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W5Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W5Weight1858", "RectangularH3.LowDeficit.BAND.band91W5V1858", "RectangularH3.LowDeficit.BAND.band91W5WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window5VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W5VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W5VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW5Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW5Norm1858A", "RectangularH3.LowDeficit.BAND.BandW5Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW5Norm1858B", "RectangularH3.LowDeficit.BAND.BandW5Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW5Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW5Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW5Norm1858R", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW5Norm1858C", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW5Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW5Norm1858L", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window5CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W5CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W5VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W5VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W5VExact1858", "RectangularH3.LowDeficit.BAND.band91W5CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW5Kernel1858", "_private.BandW5Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW5Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW5Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window5Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W5Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W5Post1858", "RectangularH3.LowDeficit.BAND.band91_window5_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window5_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window5_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window5Carry1858", "RectangularH3.LowDeficit.BAND.band91_window5_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Read131858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW6Read131858AWords", "RectangularH3.LowDeficit.BAND.BandW6Read131858A", "RectangularH3.LowDeficit.BAND.BandW6Read131858BWords", "RectangularH3.LowDeficit.BAND.BandW6Read131858B", "RectangularH3.LowDeficit.BAND.BandW6Read131858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Read131858BWordRead", "RectangularH3.LowDeficit.BAND.BandW6Read131858QWords", "RectangularH3.LowDeficit.BAND.BandW6Read131858Q", "RectangularH3.LowDeficit.BAND.BandW6Read131858RWords", "RectangularH3.LowDeficit.BAND.BandW6Read131858R", "RectangularH3.LowDeficit.BAND.BandW6Read131858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Read131858Packed", "RectangularH3.LowDeficit.BAND.BandW6Read131858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW6Read131858Packed._proof_1_1
