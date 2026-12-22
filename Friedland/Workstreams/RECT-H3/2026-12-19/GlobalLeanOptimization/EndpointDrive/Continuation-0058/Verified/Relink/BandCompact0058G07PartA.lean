import BandCompact0058G06
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window6OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W6OldReader1858", "RectangularH3.LowDeficit.BAND.band91W6OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W6OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W6OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm97/Band91ArmFast971858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast971858R", "RectangularH3.LowDeficit.BAND.ArmFast971858Nat", "RectangularH3.LowDeficit.BAND.ArmFast971858Q", "RectangularH3.LowDeficit.BAND.ArmFast971858Quo", "RectangularH3.LowDeficit.BAND.ArmFast971858X", "RectangularH3.LowDeficit.BAND.ArmFast971858Y", "RectangularH3.LowDeficit.BAND.ArmFast971858Weight", "RectangularH3.LowDeficit.BAND.ArmFast971858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast971858Packed", "RectangularH3.LowDeficit.BAND.ArmFast971858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast971858XRead", "RectangularH3.LowDeficit.BAND.ArmFast971858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast971858YRead", "_private.Band91ArmFast971858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast971858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast971858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast971858Physical", "RectangularH3.LowDeficit.BAND.ArmFast971858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW6Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW6Physical1858A", "RectangularH3.LowDeficit.BAND.BandW6Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW6Physical1858B", "RectangularH3.LowDeficit.BAND.BandW6Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW6Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW6Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW6Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW6Physical1858R", "RectangularH3.LowDeficit.BAND.BandW6Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW6Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW6Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW6Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW6Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm14/Band91ArmFast141858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast141858R", "RectangularH3.LowDeficit.BAND.ArmFast141858Nat", "RectangularH3.LowDeficit.BAND.ArmFast141858Q", "RectangularH3.LowDeficit.BAND.ArmFast141858Quo", "RectangularH3.LowDeficit.BAND.ArmFast141858X", "RectangularH3.LowDeficit.BAND.ArmFast141858Y", "RectangularH3.LowDeficit.BAND.ArmFast141858Weight", "RectangularH3.LowDeficit.BAND.ArmFast141858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858Packed", "RectangularH3.LowDeficit.BAND.ArmFast141858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858XRead", "RectangularH3.LowDeficit.BAND.ArmFast141858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858YRead", "_private.Band91ArmFast141858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast141858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast141858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast141858W", "RectangularH3.LowDeficit.BAND.ArmFast141858Word", "RectangularH3.LowDeficit.BAND.ArmFast141858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast141858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm14/Band91Arm14NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm14Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm14NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast141858NN", "RectangularH3.LowDeficit.BAND.nArm141818", "RectangularH3.LowDeficit.BAND.ArmFast141858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858Free", "RectangularH3.LowDeficit.BAND.ArmFast141858QQ", "RectangularH3.LowDeficit.BAND.ArmFast141858RR", "RectangularH3.LowDeficit.BAND.ArmFast141858U", "RectangularH3.LowDeficit.BAND.ArmFast141858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast141858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858Piv", "RectangularH3.LowDeficit.BAND.ArmFast141858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast141858Rel", "RectangularH3.LowDeficit.BAND.arm14_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm15/Band91ArmFast151858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast151858R", "RectangularH3.LowDeficit.BAND.ArmFast151858Nat", "RectangularH3.LowDeficit.BAND.ArmFast151858Q", "RectangularH3.LowDeficit.BAND.ArmFast151858Quo", "RectangularH3.LowDeficit.BAND.ArmFast151858X", "RectangularH3.LowDeficit.BAND.ArmFast151858Y", "RectangularH3.LowDeficit.BAND.ArmFast151858Weight", "RectangularH3.LowDeficit.BAND.ArmFast151858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858Packed", "RectangularH3.LowDeficit.BAND.ArmFast151858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858XRead", "RectangularH3.LowDeficit.BAND.ArmFast151858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858YRead", "_private.Band91ArmFast151858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast151858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast151858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast151858W", "RectangularH3.LowDeficit.BAND.ArmFast151858Word", "RectangularH3.LowDeficit.BAND.ArmFast151858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast151858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm15/Band91Arm15NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm15Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm15NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast151858NN", "RectangularH3.LowDeficit.BAND.nArm151818", "RectangularH3.LowDeficit.BAND.ArmFast151858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858Free", "RectangularH3.LowDeficit.BAND.ArmFast151858QQ", "RectangularH3.LowDeficit.BAND.ArmFast151858RR", "RectangularH3.LowDeficit.BAND.ArmFast151858U", "RectangularH3.LowDeficit.BAND.ArmFast151858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast151858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858Piv", "RectangularH3.LowDeficit.BAND.ArmFast151858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast151858Rel", "RectangularH3.LowDeficit.BAND.arm15_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window6VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W6Fresh1858", "RectangularH3.LowDeficit.BAND.band91W6OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W6OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W6OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W6Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W6Pick1858", "RectangularH3.LowDeficit.BAND.band91W6Slot1858", "RectangularH3.LowDeficit.BAND.band91W6Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6Support1858", "RectangularH3.LowDeficit.BAND.band91W6Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W6Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W6Weight1858", "RectangularH3.LowDeficit.BAND.band91W6V1858", "RectangularH3.LowDeficit.BAND.band91W6WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window6VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W6VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W6VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W6VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW6Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW6Norm1858A", "RectangularH3.LowDeficit.BAND.BandW6Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW6Norm1858B", "RectangularH3.LowDeficit.BAND.BandW6Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW6Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW6Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW6Norm1858R", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW6Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW6Norm1858C", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW6Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW6Norm1858L", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW6Norm1858Pivot"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW6Norm1858Pivot
