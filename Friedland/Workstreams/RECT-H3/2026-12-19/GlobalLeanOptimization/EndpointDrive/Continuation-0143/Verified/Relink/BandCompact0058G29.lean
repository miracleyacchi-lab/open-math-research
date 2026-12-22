import BandCompact0058G29PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW39Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW39Norm1858A", "RectangularH3.LowDeficit.BAND.BandW39Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW39Norm1858B", "RectangularH3.LowDeficit.BAND.BandW39Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW39Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW39Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW39Norm1858R", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW39Norm1858C", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW39Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW39Norm1858L", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window39CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W39CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W39VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W39VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W39VExact1858", "RectangularH3.LowDeficit.BAND.band91W39CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW39Kernel1858", "_private.BandW39Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW39Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW39Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window39Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W39Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W39Post1858", "RectangularH3.LowDeficit.BAND.band91_window39_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window39_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window39_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window39Carry1858", "RectangularH3.LowDeficit.BAND.band91_window39_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Read871858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW40Read871858AWords", "RectangularH3.LowDeficit.BAND.BandW40Read871858A", "RectangularH3.LowDeficit.BAND.BandW40Read871858BWords", "RectangularH3.LowDeficit.BAND.BandW40Read871858B", "RectangularH3.LowDeficit.BAND.BandW40Read871858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Read871858BWordRead", "RectangularH3.LowDeficit.BAND.BandW40Read871858QWords", "RectangularH3.LowDeficit.BAND.BandW40Read871858Q", "RectangularH3.LowDeficit.BAND.BandW40Read871858RWords", "RectangularH3.LowDeficit.BAND.BandW40Read871858R", "RectangularH3.LowDeficit.BAND.BandW40Read871858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Read871858Packed", "RectangularH3.LowDeficit.BAND.BandW40Read871858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window40OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W40OldReader1858", "RectangularH3.LowDeficit.BAND.band91W40OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W40OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W40OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W40OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm131/Band91ArmFast1311858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1311858R", "RectangularH3.LowDeficit.BAND.ArmFast1311858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1311858Q", "RectangularH3.LowDeficit.BAND.ArmFast1311858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1311858X", "RectangularH3.LowDeficit.BAND.ArmFast1311858Y", "RectangularH3.LowDeficit.BAND.ArmFast1311858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1311858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1311858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1311858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1311858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1311858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1311858YRead", "_private.Band91ArmFast1311858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1311858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1311858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1311858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1311858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW40Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW40Physical1858A", "RectangularH3.LowDeficit.BAND.BandW40Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW40Physical1858B", "RectangularH3.LowDeficit.BAND.BandW40Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW40Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW40Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW40Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW40Physical1858R", "RectangularH3.LowDeficit.BAND.BandW40Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW40Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW40Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW40Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW40Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW40Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW40Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm88/Band91ArmFast881858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast881858R", "RectangularH3.LowDeficit.BAND.ArmFast881858Nat", "RectangularH3.LowDeficit.BAND.ArmFast881858Q", "RectangularH3.LowDeficit.BAND.ArmFast881858Quo", "RectangularH3.LowDeficit.BAND.ArmFast881858X", "RectangularH3.LowDeficit.BAND.ArmFast881858Y", "RectangularH3.LowDeficit.BAND.ArmFast881858Weight", "RectangularH3.LowDeficit.BAND.ArmFast881858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858Packed", "RectangularH3.LowDeficit.BAND.ArmFast881858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858XRead", "RectangularH3.LowDeficit.BAND.ArmFast881858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858YRead", "_private.Band91ArmFast881858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast881858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast881858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast881858W", "RectangularH3.LowDeficit.BAND.ArmFast881858Word", "RectangularH3.LowDeficit.BAND.ArmFast881858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast881858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm88/Band91Arm88NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm88Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm88NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast881858NN", "RectangularH3.LowDeficit.BAND.nArm881818", "RectangularH3.LowDeficit.BAND.ArmFast881858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858Free", "RectangularH3.LowDeficit.BAND.ArmFast881858QQ", "RectangularH3.LowDeficit.BAND.ArmFast881858RR", "RectangularH3.LowDeficit.BAND.ArmFast881858U", "RectangularH3.LowDeficit.BAND.ArmFast881858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast881858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858Piv", "RectangularH3.LowDeficit.BAND.ArmFast881858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast881858Rel", "RectangularH3.LowDeficit.BAND.arm88_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm88NativeKernel1818
