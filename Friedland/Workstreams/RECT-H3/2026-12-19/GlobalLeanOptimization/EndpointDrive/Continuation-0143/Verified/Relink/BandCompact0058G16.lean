import BandCompact0058G16PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window19CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W19CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W19VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W19VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W19VExact1858", "RectangularH3.LowDeficit.BAND.band91W19CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW19Kernel1858", "_private.BandW19Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW19Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW19Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window19Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W19Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W19Post1858", "RectangularH3.LowDeficit.BAND.band91_window19_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window19_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window19_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window19Carry1858", "RectangularH3.LowDeficit.BAND.band91_window19_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Read431858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW20Read431858AWords", "RectangularH3.LowDeficit.BAND.BandW20Read431858A", "RectangularH3.LowDeficit.BAND.BandW20Read431858BWords", "RectangularH3.LowDeficit.BAND.BandW20Read431858B", "RectangularH3.LowDeficit.BAND.BandW20Read431858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Read431858BWordRead", "RectangularH3.LowDeficit.BAND.BandW20Read431858QWords", "RectangularH3.LowDeficit.BAND.BandW20Read431858Q", "RectangularH3.LowDeficit.BAND.BandW20Read431858RWords", "RectangularH3.LowDeficit.BAND.BandW20Read431858R", "RectangularH3.LowDeficit.BAND.BandW20Read431858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Read431858Packed", "RectangularH3.LowDeficit.BAND.BandW20Read431858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window20OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W20OldReader1858", "RectangularH3.LowDeficit.BAND.band91W20OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W20OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W20OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W20OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm111/Band91ArmFast1111858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1111858R", "RectangularH3.LowDeficit.BAND.ArmFast1111858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1111858Q", "RectangularH3.LowDeficit.BAND.ArmFast1111858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1111858X", "RectangularH3.LowDeficit.BAND.ArmFast1111858Y", "RectangularH3.LowDeficit.BAND.ArmFast1111858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1111858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1111858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1111858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1111858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1111858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1111858YRead", "_private.Band91ArmFast1111858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1111858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1111858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1111858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1111858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW20Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW20Physical1858A", "RectangularH3.LowDeficit.BAND.BandW20Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW20Physical1858B", "RectangularH3.LowDeficit.BAND.BandW20Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW20Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW20Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW20Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW20Physical1858R", "RectangularH3.LowDeficit.BAND.BandW20Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW20Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW20Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW20Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW20Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW20Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW20Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm44/Band91ArmFast441858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast441858R", "RectangularH3.LowDeficit.BAND.ArmFast441858Nat", "RectangularH3.LowDeficit.BAND.ArmFast441858Q", "RectangularH3.LowDeficit.BAND.ArmFast441858Quo", "RectangularH3.LowDeficit.BAND.ArmFast441858X", "RectangularH3.LowDeficit.BAND.ArmFast441858Y", "RectangularH3.LowDeficit.BAND.ArmFast441858Weight", "RectangularH3.LowDeficit.BAND.ArmFast441858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858Packed", "RectangularH3.LowDeficit.BAND.ArmFast441858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858XRead", "RectangularH3.LowDeficit.BAND.ArmFast441858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858YRead", "_private.Band91ArmFast441858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast441858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast441858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast441858W", "RectangularH3.LowDeficit.BAND.ArmFast441858Word", "RectangularH3.LowDeficit.BAND.ArmFast441858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast441858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm44/Band91Arm44NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm44Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm44NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast441858NN", "RectangularH3.LowDeficit.BAND.nArm441818", "RectangularH3.LowDeficit.BAND.ArmFast441858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858Free", "RectangularH3.LowDeficit.BAND.ArmFast441858QQ", "RectangularH3.LowDeficit.BAND.ArmFast441858RR", "RectangularH3.LowDeficit.BAND.ArmFast441858U", "RectangularH3.LowDeficit.BAND.ArmFast441858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast441858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858Piv", "RectangularH3.LowDeficit.BAND.ArmFast441858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast441858Rel", "RectangularH3.LowDeficit.BAND.arm44_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm45/Band91ArmFast451858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast451858R", "RectangularH3.LowDeficit.BAND.ArmFast451858Nat", "RectangularH3.LowDeficit.BAND.ArmFast451858Q", "RectangularH3.LowDeficit.BAND.ArmFast451858Quo", "RectangularH3.LowDeficit.BAND.ArmFast451858X", "RectangularH3.LowDeficit.BAND.ArmFast451858Y", "RectangularH3.LowDeficit.BAND.ArmFast451858Weight", "RectangularH3.LowDeficit.BAND.ArmFast451858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858Packed", "RectangularH3.LowDeficit.BAND.ArmFast451858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858XRead", "RectangularH3.LowDeficit.BAND.ArmFast451858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858YRead", "_private.Band91ArmFast451858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast451858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast451858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast451858W", "RectangularH3.LowDeficit.BAND.ArmFast451858Word", "RectangularH3.LowDeficit.BAND.ArmFast451858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast451858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm45/Band91Arm45NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm45Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm45NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast451858NN", "RectangularH3.LowDeficit.BAND.nArm451818", "RectangularH3.LowDeficit.BAND.ArmFast451858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858Free", "RectangularH3.LowDeficit.BAND.ArmFast451858QQ", "RectangularH3.LowDeficit.BAND.ArmFast451858RR", "RectangularH3.LowDeficit.BAND.ArmFast451858U", "RectangularH3.LowDeficit.BAND.ArmFast451858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast451858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858Piv", "RectangularH3.LowDeficit.BAND.ArmFast451858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast451858Rel", "RectangularH3.LowDeficit.BAND.arm45_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm45NativeKernel1818
