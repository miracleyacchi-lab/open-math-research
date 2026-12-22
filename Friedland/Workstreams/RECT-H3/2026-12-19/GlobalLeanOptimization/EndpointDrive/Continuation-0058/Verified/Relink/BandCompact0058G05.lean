import BandCompact0058G05Part00A
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window3Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W3Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W3Post1858", "RectangularH3.LowDeficit.BAND.band91_window3_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window3_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window3_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window3Carry1858", "RectangularH3.LowDeficit.BAND.band91_window3_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Read81858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW4Read81858AWords", "RectangularH3.LowDeficit.BAND.BandW4Read81858A", "RectangularH3.LowDeficit.BAND.BandW4Read81858BWords", "RectangularH3.LowDeficit.BAND.BandW4Read81858B", "RectangularH3.LowDeficit.BAND.BandW4Read81858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Read81858BWordRead", "RectangularH3.LowDeficit.BAND.BandW4Read81858QWords", "RectangularH3.LowDeficit.BAND.BandW4Read81858Q", "RectangularH3.LowDeficit.BAND.BandW4Read81858RWords", "RectangularH3.LowDeficit.BAND.BandW4Read81858R", "RectangularH3.LowDeficit.BAND.BandW4Read81858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Read81858Packed", "RectangularH3.LowDeficit.BAND.BandW4Read81858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window4OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W4OldReader1858", "RectangularH3.LowDeficit.BAND.band91W4OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W4OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W4OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm95/Band91ArmFast951858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast951858R", "RectangularH3.LowDeficit.BAND.ArmFast951858Nat", "RectangularH3.LowDeficit.BAND.ArmFast951858Q", "RectangularH3.LowDeficit.BAND.ArmFast951858Quo", "RectangularH3.LowDeficit.BAND.ArmFast951858X", "RectangularH3.LowDeficit.BAND.ArmFast951858Y", "RectangularH3.LowDeficit.BAND.ArmFast951858Weight", "RectangularH3.LowDeficit.BAND.ArmFast951858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast951858Packed", "RectangularH3.LowDeficit.BAND.ArmFast951858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast951858XRead", "RectangularH3.LowDeficit.BAND.ArmFast951858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast951858YRead", "_private.Band91ArmFast951858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast951858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast951858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast951858Physical", "RectangularH3.LowDeficit.BAND.ArmFast951858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW4Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW4Physical1858A", "RectangularH3.LowDeficit.BAND.BandW4Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW4Physical1858B", "RectangularH3.LowDeficit.BAND.BandW4Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW4Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW4Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW4Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW4Physical1858R", "RectangularH3.LowDeficit.BAND.BandW4Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW4Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW4Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW4Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW4Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW4Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW4Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm9/Band91ArmFast91858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast91858R", "RectangularH3.LowDeficit.BAND.ArmFast91858Nat", "RectangularH3.LowDeficit.BAND.ArmFast91858Q", "RectangularH3.LowDeficit.BAND.ArmFast91858Quo", "RectangularH3.LowDeficit.BAND.ArmFast91858X", "RectangularH3.LowDeficit.BAND.ArmFast91858Y", "RectangularH3.LowDeficit.BAND.ArmFast91858Weight", "RectangularH3.LowDeficit.BAND.ArmFast91858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858Packed", "RectangularH3.LowDeficit.BAND.ArmFast91858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858XRead", "RectangularH3.LowDeficit.BAND.ArmFast91858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858YRead", "_private.Band91ArmFast91858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast91858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast91858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast91858W", "RectangularH3.LowDeficit.BAND.ArmFast91858Word", "RectangularH3.LowDeficit.BAND.ArmFast91858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast91858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm9/Band91Arm9NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm9Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm9NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast91858NN", "RectangularH3.LowDeficit.BAND.nArm91818", "RectangularH3.LowDeficit.BAND.ArmFast91858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858Free", "RectangularH3.LowDeficit.BAND.ArmFast91858QQ", "RectangularH3.LowDeficit.BAND.ArmFast91858RR", "RectangularH3.LowDeficit.BAND.ArmFast91858U", "RectangularH3.LowDeficit.BAND.ArmFast91858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast91858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858Piv", "RectangularH3.LowDeficit.BAND.ArmFast91858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast91858Rel", "RectangularH3.LowDeficit.BAND.arm9_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm10/Band91ArmFast101858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast101858R", "RectangularH3.LowDeficit.BAND.ArmFast101858Nat", "RectangularH3.LowDeficit.BAND.ArmFast101858Q", "RectangularH3.LowDeficit.BAND.ArmFast101858Quo", "RectangularH3.LowDeficit.BAND.ArmFast101858X", "RectangularH3.LowDeficit.BAND.ArmFast101858Y", "RectangularH3.LowDeficit.BAND.ArmFast101858Weight", "RectangularH3.LowDeficit.BAND.ArmFast101858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858Packed", "RectangularH3.LowDeficit.BAND.ArmFast101858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858XRead", "RectangularH3.LowDeficit.BAND.ArmFast101858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858YRead", "_private.Band91ArmFast101858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast101858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast101858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast101858W", "RectangularH3.LowDeficit.BAND.ArmFast101858Word", "RectangularH3.LowDeficit.BAND.ArmFast101858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast101858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm10/Band91Arm10NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm10Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm10NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast101858NN", "RectangularH3.LowDeficit.BAND.nArm101818", "RectangularH3.LowDeficit.BAND.ArmFast101858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858Free", "RectangularH3.LowDeficit.BAND.ArmFast101858QQ", "RectangularH3.LowDeficit.BAND.ArmFast101858RR", "RectangularH3.LowDeficit.BAND.ArmFast101858U", "RectangularH3.LowDeficit.BAND.ArmFast101858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast101858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858Piv", "RectangularH3.LowDeficit.BAND.ArmFast101858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast101858Rel", "RectangularH3.LowDeficit.BAND.arm10_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window4VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W4Fresh1858", "RectangularH3.LowDeficit.BAND.band91W4OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W4OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W4OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W4Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W4Pick1858", "RectangularH3.LowDeficit.BAND.band91W4Slot1858", "RectangularH3.LowDeficit.BAND.band91W4Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4Support1858", "RectangularH3.LowDeficit.BAND.band91W4Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W4Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W4Weight1858", "RectangularH3.LowDeficit.BAND.band91W4V1858", "RectangularH3.LowDeficit.BAND.band91W4WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window4VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W4VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W4VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W4VRows01858"]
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
#print axioms RectangularH3.LowDeficit.BAND.band91W4VRows01858._proof_1_1
