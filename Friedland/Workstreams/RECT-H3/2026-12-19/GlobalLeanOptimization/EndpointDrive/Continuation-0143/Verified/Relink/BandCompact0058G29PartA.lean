import BandCompact0058G28
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window38Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W38Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W38Post1858", "RectangularH3.LowDeficit.BAND.band91_window38_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window38_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window38_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window38Carry1858", "RectangularH3.LowDeficit.BAND.band91_window38_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Read851858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW39Read851858AWords", "RectangularH3.LowDeficit.BAND.BandW39Read851858A", "RectangularH3.LowDeficit.BAND.BandW39Read851858BWords", "RectangularH3.LowDeficit.BAND.BandW39Read851858B", "RectangularH3.LowDeficit.BAND.BandW39Read851858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Read851858BWordRead", "RectangularH3.LowDeficit.BAND.BandW39Read851858QWords", "RectangularH3.LowDeficit.BAND.BandW39Read851858Q", "RectangularH3.LowDeficit.BAND.BandW39Read851858RWords", "RectangularH3.LowDeficit.BAND.BandW39Read851858R", "RectangularH3.LowDeficit.BAND.BandW39Read851858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Read851858Packed", "RectangularH3.LowDeficit.BAND.BandW39Read851858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window39OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W39OldReader1858", "RectangularH3.LowDeficit.BAND.band91W39OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W39OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W39OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm130/Band91ArmFast1301858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1301858R", "RectangularH3.LowDeficit.BAND.ArmFast1301858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1301858Q", "RectangularH3.LowDeficit.BAND.ArmFast1301858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1301858X", "RectangularH3.LowDeficit.BAND.ArmFast1301858Y", "RectangularH3.LowDeficit.BAND.ArmFast1301858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1301858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1301858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1301858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1301858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1301858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1301858YRead", "_private.Band91ArmFast1301858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1301858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1301858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1301858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1301858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW39Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW39Physical1858A", "RectangularH3.LowDeficit.BAND.BandW39Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW39Physical1858B", "RectangularH3.LowDeficit.BAND.BandW39Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW39Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW39Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW39Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW39Physical1858R", "RectangularH3.LowDeficit.BAND.BandW39Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW39Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW39Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW39Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW39Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW39Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW39Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm86/Band91ArmFast861858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast861858R", "RectangularH3.LowDeficit.BAND.ArmFast861858Nat", "RectangularH3.LowDeficit.BAND.ArmFast861858Q", "RectangularH3.LowDeficit.BAND.ArmFast861858Quo", "RectangularH3.LowDeficit.BAND.ArmFast861858X", "RectangularH3.LowDeficit.BAND.ArmFast861858Y", "RectangularH3.LowDeficit.BAND.ArmFast861858Weight", "RectangularH3.LowDeficit.BAND.ArmFast861858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858Packed", "RectangularH3.LowDeficit.BAND.ArmFast861858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858XRead", "RectangularH3.LowDeficit.BAND.ArmFast861858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858YRead", "_private.Band91ArmFast861858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast861858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast861858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast861858W", "RectangularH3.LowDeficit.BAND.ArmFast861858Word", "RectangularH3.LowDeficit.BAND.ArmFast861858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast861858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm86/Band91Arm86NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm86Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm86NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast861858NN", "RectangularH3.LowDeficit.BAND.nArm861818", "RectangularH3.LowDeficit.BAND.ArmFast861858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858Free", "RectangularH3.LowDeficit.BAND.ArmFast861858QQ", "RectangularH3.LowDeficit.BAND.ArmFast861858RR", "RectangularH3.LowDeficit.BAND.ArmFast861858U", "RectangularH3.LowDeficit.BAND.ArmFast861858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast861858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858Piv", "RectangularH3.LowDeficit.BAND.ArmFast861858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast861858Rel", "RectangularH3.LowDeficit.BAND.arm86_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm87/Band91ArmFast871858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast871858R", "RectangularH3.LowDeficit.BAND.ArmFast871858Nat", "RectangularH3.LowDeficit.BAND.ArmFast871858Q", "RectangularH3.LowDeficit.BAND.ArmFast871858Quo", "RectangularH3.LowDeficit.BAND.ArmFast871858X", "RectangularH3.LowDeficit.BAND.ArmFast871858Y", "RectangularH3.LowDeficit.BAND.ArmFast871858Weight", "RectangularH3.LowDeficit.BAND.ArmFast871858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858Packed", "RectangularH3.LowDeficit.BAND.ArmFast871858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858XRead", "RectangularH3.LowDeficit.BAND.ArmFast871858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858YRead", "_private.Band91ArmFast871858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast871858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast871858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast871858W", "RectangularH3.LowDeficit.BAND.ArmFast871858Word", "RectangularH3.LowDeficit.BAND.ArmFast871858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast871858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm87/Band91Arm87NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm87Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm87NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast871858NN", "RectangularH3.LowDeficit.BAND.nArm871818", "RectangularH3.LowDeficit.BAND.ArmFast871858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858Free", "RectangularH3.LowDeficit.BAND.ArmFast871858QQ", "RectangularH3.LowDeficit.BAND.ArmFast871858RR", "RectangularH3.LowDeficit.BAND.ArmFast871858U", "RectangularH3.LowDeficit.BAND.ArmFast871858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast871858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858Piv", "RectangularH3.LowDeficit.BAND.ArmFast871858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast871858Rel", "RectangularH3.LowDeficit.BAND.arm87_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window39VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W39Fresh1858", "RectangularH3.LowDeficit.BAND.band91W39OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W39OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W39OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W39Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W39Pick1858", "RectangularH3.LowDeficit.BAND.band91W39Slot1858", "RectangularH3.LowDeficit.BAND.band91W39Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39Support1858", "RectangularH3.LowDeficit.BAND.band91W39Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W39Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W39Weight1858", "RectangularH3.LowDeficit.BAND.band91W39V1858", "RectangularH3.LowDeficit.BAND.band91W39WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window39VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W39VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W39VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W39VRows01858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91W39VRows01858
