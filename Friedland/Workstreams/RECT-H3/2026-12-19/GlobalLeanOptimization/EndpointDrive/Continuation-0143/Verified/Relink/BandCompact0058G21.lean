import BandCompact0058G21PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm59/Band91Arm59NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm59Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm59NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast591858NN", "RectangularH3.LowDeficit.BAND.nArm591818", "RectangularH3.LowDeficit.BAND.ArmFast591858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858Free", "RectangularH3.LowDeficit.BAND.ArmFast591858QQ", "RectangularH3.LowDeficit.BAND.ArmFast591858RR", "RectangularH3.LowDeficit.BAND.ArmFast591858U", "RectangularH3.LowDeficit.BAND.ArmFast591858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast591858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858Piv", "RectangularH3.LowDeficit.BAND.ArmFast591858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858Rel", "RectangularH3.LowDeficit.BAND.arm59_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm60/Band91ArmFast601858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast601858R", "RectangularH3.LowDeficit.BAND.ArmFast601858Nat", "RectangularH3.LowDeficit.BAND.ArmFast601858Q", "RectangularH3.LowDeficit.BAND.ArmFast601858Quo", "RectangularH3.LowDeficit.BAND.ArmFast601858X", "RectangularH3.LowDeficit.BAND.ArmFast601858Y", "RectangularH3.LowDeficit.BAND.ArmFast601858Weight", "RectangularH3.LowDeficit.BAND.ArmFast601858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858Packed", "RectangularH3.LowDeficit.BAND.ArmFast601858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858XRead", "RectangularH3.LowDeficit.BAND.ArmFast601858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858YRead", "_private.Band91ArmFast601858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast601858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast601858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast601858W", "RectangularH3.LowDeficit.BAND.ArmFast601858Word", "RectangularH3.LowDeficit.BAND.ArmFast601858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast601858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm60/Band91Arm60NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm60Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm60NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast601858NN", "RectangularH3.LowDeficit.BAND.nArm601818", "RectangularH3.LowDeficit.BAND.ArmFast601858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858Free", "RectangularH3.LowDeficit.BAND.ArmFast601858QQ", "RectangularH3.LowDeficit.BAND.ArmFast601858RR", "RectangularH3.LowDeficit.BAND.ArmFast601858U", "RectangularH3.LowDeficit.BAND.ArmFast601858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast601858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858Piv", "RectangularH3.LowDeficit.BAND.ArmFast601858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast601858Rel", "RectangularH3.LowDeficit.BAND.arm60_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm61/Band91ArmFast611858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast611858R", "RectangularH3.LowDeficit.BAND.ArmFast611858Nat", "RectangularH3.LowDeficit.BAND.ArmFast611858Q", "RectangularH3.LowDeficit.BAND.ArmFast611858Quo", "RectangularH3.LowDeficit.BAND.ArmFast611858X", "RectangularH3.LowDeficit.BAND.ArmFast611858Y", "RectangularH3.LowDeficit.BAND.ArmFast611858Weight", "RectangularH3.LowDeficit.BAND.ArmFast611858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858Packed", "RectangularH3.LowDeficit.BAND.ArmFast611858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858XRead", "RectangularH3.LowDeficit.BAND.ArmFast611858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858YRead", "_private.Band91ArmFast611858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast611858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast611858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast611858W", "RectangularH3.LowDeficit.BAND.ArmFast611858Word", "RectangularH3.LowDeficit.BAND.ArmFast611858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast611858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm61/Band91Arm61NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm61Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm61NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast611858NN", "RectangularH3.LowDeficit.BAND.nArm611818", "RectangularH3.LowDeficit.BAND.ArmFast611858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858Free", "RectangularH3.LowDeficit.BAND.ArmFast611858QQ", "RectangularH3.LowDeficit.BAND.ArmFast611858RR", "RectangularH3.LowDeficit.BAND.ArmFast611858U", "RectangularH3.LowDeficit.BAND.ArmFast611858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast611858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858Piv", "RectangularH3.LowDeficit.BAND.ArmFast611858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast611858Rel", "RectangularH3.LowDeficit.BAND.arm61_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W27Fresh1858", "RectangularH3.LowDeficit.BAND.band91W27OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W27OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W27OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W27Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W27Pick1858", "RectangularH3.LowDeficit.BAND.band91W27Slot1858", "RectangularH3.LowDeficit.BAND.band91W27Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27Support1858", "RectangularH3.LowDeficit.BAND.band91W27Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W27Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W27Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W27Weight1858", "RectangularH3.LowDeficit.BAND.band91W27V1858", "RectangularH3.LowDeficit.BAND.band91W27WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W27VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W27VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW27Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW27Norm1858A", "RectangularH3.LowDeficit.BAND.BandW27Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW27Norm1858B", "RectangularH3.LowDeficit.BAND.BandW27Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW27Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW27Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW27Norm1858R", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW27Norm1858C", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW27Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW27Norm1858L", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W27CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W27VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W27VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W27VExact1858", "RectangularH3.LowDeficit.BAND.band91W27CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW27Kernel1858", "_private.BandW27Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW27Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW27Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W27Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W27Post1858", "RectangularH3.LowDeficit.BAND.band91_window27_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window27_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window27_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window27Carry1858", "RectangularH3.LowDeficit.BAND.band91_window27_actual_carry1858"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window27Carry1858
