import BandCompact0058G27PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW36Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW36Norm1858A", "RectangularH3.LowDeficit.BAND.BandW36Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW36Norm1858B", "RectangularH3.LowDeficit.BAND.BandW36Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW36Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW36Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW36Norm1858R", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW36Norm1858C", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW36Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW36Norm1858L", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW36Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window36CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W36CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W36Fresh1858", "RectangularH3.LowDeficit.BAND.band91W36OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W36OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W36Slot1858", "RectangularH3.LowDeficit.BAND.band91W36Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W36Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W36Weight1858", "RectangularH3.LowDeficit.BAND.band91W36V1858", "RectangularH3.LowDeficit.BAND.band91W36VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W36VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W36VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W36VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36VRows01858", "RectangularH3.LowDeficit.BAND.band91W36VExact1858", "RectangularH3.LowDeficit.BAND.band91W36CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W36OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W36Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W36Pick1858", "RectangularH3.LowDeficit.BAND.band91W36Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36Support1858", "RectangularH3.LowDeficit.BAND.band91W36WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W36WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW36Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW36Kernel1858", "_private.BandW36Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW36Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW36Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window36Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W36Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W36Post1858", "RectangularH3.LowDeficit.BAND.band91_window36_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window36_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window36_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window36Carry1858", "RectangularH3.LowDeficit.BAND.band91_window36_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Read801858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW37Read801858AWords", "RectangularH3.LowDeficit.BAND.BandW37Read801858A", "RectangularH3.LowDeficit.BAND.BandW37Read801858BWords", "RectangularH3.LowDeficit.BAND.BandW37Read801858B", "RectangularH3.LowDeficit.BAND.BandW37Read801858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Read801858BWordRead", "RectangularH3.LowDeficit.BAND.BandW37Read801858QWords", "RectangularH3.LowDeficit.BAND.BandW37Read801858Q", "RectangularH3.LowDeficit.BAND.BandW37Read801858RWords", "RectangularH3.LowDeficit.BAND.BandW37Read801858R", "RectangularH3.LowDeficit.BAND.BandW37Read801858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Read801858Packed", "RectangularH3.LowDeficit.BAND.BandW37Read801858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window37OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W37OldReader1858", "RectangularH3.LowDeficit.BAND.band91W37OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W37OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W37OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W37OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm128/Band91ArmFast1281858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1281858R", "RectangularH3.LowDeficit.BAND.ArmFast1281858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1281858Q", "RectangularH3.LowDeficit.BAND.ArmFast1281858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1281858X", "RectangularH3.LowDeficit.BAND.ArmFast1281858Y", "RectangularH3.LowDeficit.BAND.ArmFast1281858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1281858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1281858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1281858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1281858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1281858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1281858YRead", "_private.Band91ArmFast1281858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1281858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1281858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1281858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1281858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW37Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW37Physical1858A", "RectangularH3.LowDeficit.BAND.BandW37Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW37Physical1858B", "RectangularH3.LowDeficit.BAND.BandW37Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW37Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW37Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW37Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW37Physical1858R", "RectangularH3.LowDeficit.BAND.BandW37Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW37Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW37Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW37Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW37Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW37Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW37Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm81/Band91ArmFast811858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast811858R", "RectangularH3.LowDeficit.BAND.ArmFast811858Nat", "RectangularH3.LowDeficit.BAND.ArmFast811858Q", "RectangularH3.LowDeficit.BAND.ArmFast811858Quo", "RectangularH3.LowDeficit.BAND.ArmFast811858X", "RectangularH3.LowDeficit.BAND.ArmFast811858Y", "RectangularH3.LowDeficit.BAND.ArmFast811858Weight", "RectangularH3.LowDeficit.BAND.ArmFast811858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858Packed", "RectangularH3.LowDeficit.BAND.ArmFast811858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858XRead", "RectangularH3.LowDeficit.BAND.ArmFast811858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858YRead", "_private.Band91ArmFast811858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast811858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast811858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast811858W", "RectangularH3.LowDeficit.BAND.ArmFast811858Word", "RectangularH3.LowDeficit.BAND.ArmFast811858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast811858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm81/Band91Arm81NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm81Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm81NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast811858NN", "RectangularH3.LowDeficit.BAND.nArm811818", "RectangularH3.LowDeficit.BAND.ArmFast811858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858Free", "RectangularH3.LowDeficit.BAND.ArmFast811858QQ", "RectangularH3.LowDeficit.BAND.ArmFast811858RR", "RectangularH3.LowDeficit.BAND.ArmFast811858U", "RectangularH3.LowDeficit.BAND.ArmFast811858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast811858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858Piv", "RectangularH3.LowDeficit.BAND.ArmFast811858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast811858Rel", "RectangularH3.LowDeficit.BAND.arm81_kernel_reconstruct1818"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm81NativeKernel1818
