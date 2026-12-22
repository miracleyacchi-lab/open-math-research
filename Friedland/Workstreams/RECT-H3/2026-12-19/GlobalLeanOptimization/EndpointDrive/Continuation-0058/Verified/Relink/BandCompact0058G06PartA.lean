import BandCompact0058G05
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW4Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW4Norm1858A", "RectangularH3.LowDeficit.BAND.BandW4Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW4Norm1858B", "RectangularH3.LowDeficit.BAND.BandW4Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW4Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW4Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW4Norm1858R", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW4Norm1858C", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW4Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW4Norm1858L", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window4CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W4CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W4VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W4VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W4VExact1858", "RectangularH3.LowDeficit.BAND.band91W4CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW4Kernel1858", "_private.BandW4Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW4Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW4Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window4Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W4Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W4Post1858", "RectangularH3.LowDeficit.BAND.band91_window4_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window4_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window4_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window4Carry1858", "RectangularH3.LowDeficit.BAND.band91_window4_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Read101858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW5Read101858AWords", "RectangularH3.LowDeficit.BAND.BandW5Read101858A", "RectangularH3.LowDeficit.BAND.BandW5Read101858BWords", "RectangularH3.LowDeficit.BAND.BandW5Read101858B", "RectangularH3.LowDeficit.BAND.BandW5Read101858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Read101858BWordRead", "RectangularH3.LowDeficit.BAND.BandW5Read101858QWords", "RectangularH3.LowDeficit.BAND.BandW5Read101858Q", "RectangularH3.LowDeficit.BAND.BandW5Read101858RWords", "RectangularH3.LowDeficit.BAND.BandW5Read101858R", "RectangularH3.LowDeficit.BAND.BandW5Read101858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Read101858Packed", "RectangularH3.LowDeficit.BAND.BandW5Read101858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window5OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W5OldReader1858", "RectangularH3.LowDeficit.BAND.band91W5OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W5OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W5OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W5OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm96/Band91ArmFast961858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast961858R", "RectangularH3.LowDeficit.BAND.ArmFast961858Nat", "RectangularH3.LowDeficit.BAND.ArmFast961858Q", "RectangularH3.LowDeficit.BAND.ArmFast961858Quo", "RectangularH3.LowDeficit.BAND.ArmFast961858X", "RectangularH3.LowDeficit.BAND.ArmFast961858Y", "RectangularH3.LowDeficit.BAND.ArmFast961858Weight", "RectangularH3.LowDeficit.BAND.ArmFast961858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast961858Packed", "RectangularH3.LowDeficit.BAND.ArmFast961858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast961858XRead", "RectangularH3.LowDeficit.BAND.ArmFast961858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast961858YRead", "_private.Band91ArmFast961858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast961858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast961858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast961858Physical", "RectangularH3.LowDeficit.BAND.ArmFast961858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW5Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW5Physical1858A", "RectangularH3.LowDeficit.BAND.BandW5Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW5Physical1858B", "RectangularH3.LowDeficit.BAND.BandW5Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW5Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW5Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW5Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW5Physical1858R", "RectangularH3.LowDeficit.BAND.BandW5Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW5Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW5Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW5Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW5Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW5Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW5Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm11/Band91ArmFast111858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast111858R", "RectangularH3.LowDeficit.BAND.ArmFast111858Nat", "RectangularH3.LowDeficit.BAND.ArmFast111858Q", "RectangularH3.LowDeficit.BAND.ArmFast111858Quo", "RectangularH3.LowDeficit.BAND.ArmFast111858X", "RectangularH3.LowDeficit.BAND.ArmFast111858Y", "RectangularH3.LowDeficit.BAND.ArmFast111858Weight", "RectangularH3.LowDeficit.BAND.ArmFast111858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858Packed", "RectangularH3.LowDeficit.BAND.ArmFast111858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858XRead", "RectangularH3.LowDeficit.BAND.ArmFast111858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858YRead", "_private.Band91ArmFast111858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast111858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast111858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast111858W", "RectangularH3.LowDeficit.BAND.ArmFast111858Word", "RectangularH3.LowDeficit.BAND.ArmFast111858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast111858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm11/Band91Arm11NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm11Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm11NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast111858NN", "RectangularH3.LowDeficit.BAND.nArm111818", "RectangularH3.LowDeficit.BAND.ArmFast111858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858Free", "RectangularH3.LowDeficit.BAND.ArmFast111858QQ", "RectangularH3.LowDeficit.BAND.ArmFast111858RR", "RectangularH3.LowDeficit.BAND.ArmFast111858U", "RectangularH3.LowDeficit.BAND.ArmFast111858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast111858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858Piv", "RectangularH3.LowDeficit.BAND.ArmFast111858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast111858Rel", "RectangularH3.LowDeficit.BAND.arm11_kernel_reconstruct1818"]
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

#print axioms RectangularH3.LowDeficit.BAND.arm11_kernel_reconstruct1818
