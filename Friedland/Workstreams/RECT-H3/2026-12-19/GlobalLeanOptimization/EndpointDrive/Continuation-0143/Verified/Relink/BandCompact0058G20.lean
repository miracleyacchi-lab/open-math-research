import BandCompact0058G20PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW25Norm1858C", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW25Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW25Norm1858L", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW25Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W25CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W25Fresh1858", "RectangularH3.LowDeficit.BAND.band91W25OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W25OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W25Slot1858", "RectangularH3.LowDeficit.BAND.band91W25Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W25Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W25Weight1858", "RectangularH3.LowDeficit.BAND.band91W25V1858", "RectangularH3.LowDeficit.BAND.band91W25VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W25VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W25VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W25VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25VRows01858", "RectangularH3.LowDeficit.BAND.band91W25VExact1858", "RectangularH3.LowDeficit.BAND.band91W25CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W25OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W25Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W25Pick1858", "RectangularH3.LowDeficit.BAND.band91W25Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25Support1858", "RectangularH3.LowDeficit.BAND.band91W25WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W25WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW25Kernel1858", "_private.BandW25Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW25Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW25Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W25Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W25Post1858", "RectangularH3.LowDeficit.BAND.band91_window25_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window25_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window25_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window25Carry1858", "RectangularH3.LowDeficit.BAND.band91_window25_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Read561858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW26Read561858AWords", "RectangularH3.LowDeficit.BAND.BandW26Read561858A", "RectangularH3.LowDeficit.BAND.BandW26Read561858BWords", "RectangularH3.LowDeficit.BAND.BandW26Read561858B", "RectangularH3.LowDeficit.BAND.BandW26Read561858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Read561858BWordRead", "RectangularH3.LowDeficit.BAND.BandW26Read561858QWords", "RectangularH3.LowDeficit.BAND.BandW26Read561858Q", "RectangularH3.LowDeficit.BAND.BandW26Read561858RWords", "RectangularH3.LowDeficit.BAND.BandW26Read561858R", "RectangularH3.LowDeficit.BAND.BandW26Read561858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Read561858Packed", "RectangularH3.LowDeficit.BAND.BandW26Read561858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W26OldReader1858", "RectangularH3.LowDeficit.BAND.band91W26OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W26OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W26OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm117/Band91ArmFast1171858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1171858R", "RectangularH3.LowDeficit.BAND.ArmFast1171858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1171858Q", "RectangularH3.LowDeficit.BAND.ArmFast1171858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1171858X", "RectangularH3.LowDeficit.BAND.ArmFast1171858Y", "RectangularH3.LowDeficit.BAND.ArmFast1171858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1171858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1171858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1171858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1171858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1171858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1171858YRead", "_private.Band91ArmFast1171858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1171858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1171858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1171858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1171858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW26Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW26Physical1858A", "RectangularH3.LowDeficit.BAND.BandW26Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW26Physical1858B", "RectangularH3.LowDeficit.BAND.BandW26Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW26Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW26Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW26Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW26Physical1858R", "RectangularH3.LowDeficit.BAND.BandW26Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW26Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW26Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW26Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW26Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm57/Band91ArmFast571858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast571858R", "RectangularH3.LowDeficit.BAND.ArmFast571858Nat", "RectangularH3.LowDeficit.BAND.ArmFast571858Q", "RectangularH3.LowDeficit.BAND.ArmFast571858Quo", "RectangularH3.LowDeficit.BAND.ArmFast571858X", "RectangularH3.LowDeficit.BAND.ArmFast571858Y", "RectangularH3.LowDeficit.BAND.ArmFast571858Weight", "RectangularH3.LowDeficit.BAND.ArmFast571858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858Packed", "RectangularH3.LowDeficit.BAND.ArmFast571858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858XRead", "RectangularH3.LowDeficit.BAND.ArmFast571858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858YRead", "_private.Band91ArmFast571858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast571858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast571858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast571858W", "RectangularH3.LowDeficit.BAND.ArmFast571858Word", "RectangularH3.LowDeficit.BAND.ArmFast571858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast571858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm57/Band91Arm57NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm57Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm57NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast571858NN", "RectangularH3.LowDeficit.BAND.nArm571818", "RectangularH3.LowDeficit.BAND.ArmFast571858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858Free", "RectangularH3.LowDeficit.BAND.ArmFast571858QQ", "RectangularH3.LowDeficit.BAND.ArmFast571858RR", "RectangularH3.LowDeficit.BAND.ArmFast571858U", "RectangularH3.LowDeficit.BAND.ArmFast571858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast571858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858Piv", "RectangularH3.LowDeficit.BAND.ArmFast571858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast571858Rel", "RectangularH3.LowDeficit.BAND.arm57_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm58/Band91ArmFast581858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast581858R", "RectangularH3.LowDeficit.BAND.ArmFast581858Nat", "RectangularH3.LowDeficit.BAND.ArmFast581858Q", "RectangularH3.LowDeficit.BAND.ArmFast581858Quo", "RectangularH3.LowDeficit.BAND.ArmFast581858X", "RectangularH3.LowDeficit.BAND.ArmFast581858Y", "RectangularH3.LowDeficit.BAND.ArmFast581858Weight", "RectangularH3.LowDeficit.BAND.ArmFast581858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858Packed", "RectangularH3.LowDeficit.BAND.ArmFast581858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858XRead", "RectangularH3.LowDeficit.BAND.ArmFast581858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858YRead", "_private.Band91ArmFast581858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast581858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast581858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast581858W", "RectangularH3.LowDeficit.BAND.ArmFast581858Word", "RectangularH3.LowDeficit.BAND.ArmFast581858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast581858AllPackedReads"]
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
#print axioms RectangularH3.LowDeficit.BAND.ArmFast581858YRead._proof_1_1
