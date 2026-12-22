import BandCompact0058G21
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Read611858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW28Read611858AWords", "RectangularH3.LowDeficit.BAND.BandW28Read611858A", "RectangularH3.LowDeficit.BAND.BandW28Read611858BWords", "RectangularH3.LowDeficit.BAND.BandW28Read611858B", "RectangularH3.LowDeficit.BAND.BandW28Read611858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Read611858BWordRead", "RectangularH3.LowDeficit.BAND.BandW28Read611858QWords", "RectangularH3.LowDeficit.BAND.BandW28Read611858Q", "RectangularH3.LowDeficit.BAND.BandW28Read611858RWords", "RectangularH3.LowDeficit.BAND.BandW28Read611858R", "RectangularH3.LowDeficit.BAND.BandW28Read611858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Read611858Packed", "RectangularH3.LowDeficit.BAND.BandW28Read611858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W28OldReader1858", "RectangularH3.LowDeficit.BAND.band91W28OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W28OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W28OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm119/Band91ArmFast1191858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1191858R", "RectangularH3.LowDeficit.BAND.ArmFast1191858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1191858Q", "RectangularH3.LowDeficit.BAND.ArmFast1191858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1191858X", "RectangularH3.LowDeficit.BAND.ArmFast1191858Y", "RectangularH3.LowDeficit.BAND.ArmFast1191858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1191858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1191858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1191858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1191858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1191858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1191858YRead", "_private.Band91ArmFast1191858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1191858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1191858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1191858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1191858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW28Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW28Physical1858A", "RectangularH3.LowDeficit.BAND.BandW28Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW28Physical1858B", "RectangularH3.LowDeficit.BAND.BandW28Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW28Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW28Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW28Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW28Physical1858R", "RectangularH3.LowDeficit.BAND.BandW28Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW28Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW28Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW28Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW28Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm62/Band91ArmFast621858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast621858R", "RectangularH3.LowDeficit.BAND.ArmFast621858Nat", "RectangularH3.LowDeficit.BAND.ArmFast621858Q", "RectangularH3.LowDeficit.BAND.ArmFast621858Quo", "RectangularH3.LowDeficit.BAND.ArmFast621858X", "RectangularH3.LowDeficit.BAND.ArmFast621858Y", "RectangularH3.LowDeficit.BAND.ArmFast621858Weight", "RectangularH3.LowDeficit.BAND.ArmFast621858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858Packed", "RectangularH3.LowDeficit.BAND.ArmFast621858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858XRead", "RectangularH3.LowDeficit.BAND.ArmFast621858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858YRead", "_private.Band91ArmFast621858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast621858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast621858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast621858W", "RectangularH3.LowDeficit.BAND.ArmFast621858Word", "RectangularH3.LowDeficit.BAND.ArmFast621858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast621858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm62/Band91Arm62NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm62Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm62NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast621858NN", "RectangularH3.LowDeficit.BAND.nArm621818", "RectangularH3.LowDeficit.BAND.ArmFast621858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858Free", "RectangularH3.LowDeficit.BAND.ArmFast621858QQ", "RectangularH3.LowDeficit.BAND.ArmFast621858RR", "RectangularH3.LowDeficit.BAND.ArmFast621858U", "RectangularH3.LowDeficit.BAND.ArmFast621858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast621858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858Piv", "RectangularH3.LowDeficit.BAND.ArmFast621858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast621858Rel", "RectangularH3.LowDeficit.BAND.arm62_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm63/Band91ArmFast631858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast631858R", "RectangularH3.LowDeficit.BAND.ArmFast631858Nat", "RectangularH3.LowDeficit.BAND.ArmFast631858Q", "RectangularH3.LowDeficit.BAND.ArmFast631858Quo", "RectangularH3.LowDeficit.BAND.ArmFast631858X", "RectangularH3.LowDeficit.BAND.ArmFast631858Y", "RectangularH3.LowDeficit.BAND.ArmFast631858Weight", "RectangularH3.LowDeficit.BAND.ArmFast631858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858Packed", "RectangularH3.LowDeficit.BAND.ArmFast631858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858XRead", "RectangularH3.LowDeficit.BAND.ArmFast631858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858YRead", "_private.Band91ArmFast631858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast631858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast631858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast631858W", "RectangularH3.LowDeficit.BAND.ArmFast631858Word", "RectangularH3.LowDeficit.BAND.ArmFast631858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast631858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm63/Band91Arm63NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm63Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm63NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast631858NN", "RectangularH3.LowDeficit.BAND.nArm631818", "RectangularH3.LowDeficit.BAND.ArmFast631858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858Free", "RectangularH3.LowDeficit.BAND.ArmFast631858QQ", "RectangularH3.LowDeficit.BAND.ArmFast631858RR", "RectangularH3.LowDeficit.BAND.ArmFast631858U", "RectangularH3.LowDeficit.BAND.ArmFast631858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast631858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858Piv", "RectangularH3.LowDeficit.BAND.ArmFast631858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast631858Rel", "RectangularH3.LowDeficit.BAND.arm63_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W28Fresh1858", "RectangularH3.LowDeficit.BAND.band91W28OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W28OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W28OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W28Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W28Pick1858", "RectangularH3.LowDeficit.BAND.band91W28Slot1858", "RectangularH3.LowDeficit.BAND.band91W28Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28Support1858", "RectangularH3.LowDeficit.BAND.band91W28Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W28Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W28Weight1858", "RectangularH3.LowDeficit.BAND.band91W28V1858", "RectangularH3.LowDeficit.BAND.band91W28WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W28VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W28VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W28VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW28Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW28Norm1858A", "RectangularH3.LowDeficit.BAND.BandW28Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW28Norm1858B", "RectangularH3.LowDeficit.BAND.BandW28Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW28Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW28Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW28Norm1858R", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW28Norm1858Exact"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW28Norm1858Exact
