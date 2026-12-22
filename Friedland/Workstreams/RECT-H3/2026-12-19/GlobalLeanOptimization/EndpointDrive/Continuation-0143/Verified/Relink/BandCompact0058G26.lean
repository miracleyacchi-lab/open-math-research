import BandCompact0058G26PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window34Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W34Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W34Post1858", "RectangularH3.LowDeficit.BAND.band91_window34_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window34_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window34_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window34Carry1858", "RectangularH3.LowDeficit.BAND.band91_window34_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Read761858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW35Read761858AWords", "RectangularH3.LowDeficit.BAND.BandW35Read761858A", "RectangularH3.LowDeficit.BAND.BandW35Read761858BWords", "RectangularH3.LowDeficit.BAND.BandW35Read761858B", "RectangularH3.LowDeficit.BAND.BandW35Read761858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Read761858BWordRead", "RectangularH3.LowDeficit.BAND.BandW35Read761858QWords", "RectangularH3.LowDeficit.BAND.BandW35Read761858Q", "RectangularH3.LowDeficit.BAND.BandW35Read761858RWords", "RectangularH3.LowDeficit.BAND.BandW35Read761858R", "RectangularH3.LowDeficit.BAND.BandW35Read761858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Read761858Packed", "RectangularH3.LowDeficit.BAND.BandW35Read761858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window35OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W35OldReader1858", "RectangularH3.LowDeficit.BAND.band91W35OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W35OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W35OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W35OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm126/Band91ArmFast1261858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1261858R", "RectangularH3.LowDeficit.BAND.ArmFast1261858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1261858Q", "RectangularH3.LowDeficit.BAND.ArmFast1261858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1261858X", "RectangularH3.LowDeficit.BAND.ArmFast1261858Y", "RectangularH3.LowDeficit.BAND.ArmFast1261858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1261858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1261858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1261858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1261858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1261858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1261858YRead", "_private.Band91ArmFast1261858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1261858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1261858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1261858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1261858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW35Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW35Physical1858A", "RectangularH3.LowDeficit.BAND.BandW35Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW35Physical1858B", "RectangularH3.LowDeficit.BAND.BandW35Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW35Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW35Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW35Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW35Physical1858R", "RectangularH3.LowDeficit.BAND.BandW35Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW35Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW35Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW35Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW35Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm77/Band91ArmFast771858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast771858R", "RectangularH3.LowDeficit.BAND.ArmFast771858Nat", "RectangularH3.LowDeficit.BAND.ArmFast771858Q", "RectangularH3.LowDeficit.BAND.ArmFast771858Quo", "RectangularH3.LowDeficit.BAND.ArmFast771858X", "RectangularH3.LowDeficit.BAND.ArmFast771858Y", "RectangularH3.LowDeficit.BAND.ArmFast771858Weight", "RectangularH3.LowDeficit.BAND.ArmFast771858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858Packed", "RectangularH3.LowDeficit.BAND.ArmFast771858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858XRead", "RectangularH3.LowDeficit.BAND.ArmFast771858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858YRead", "_private.Band91ArmFast771858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast771858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast771858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast771858W", "RectangularH3.LowDeficit.BAND.ArmFast771858Word", "RectangularH3.LowDeficit.BAND.ArmFast771858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast771858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm77/Band91Arm77NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm77Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm77NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast771858NN", "RectangularH3.LowDeficit.BAND.nArm771818", "RectangularH3.LowDeficit.BAND.ArmFast771858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858Free", "RectangularH3.LowDeficit.BAND.ArmFast771858QQ", "RectangularH3.LowDeficit.BAND.ArmFast771858RR", "RectangularH3.LowDeficit.BAND.ArmFast771858U", "RectangularH3.LowDeficit.BAND.ArmFast771858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast771858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858Piv", "RectangularH3.LowDeficit.BAND.ArmFast771858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast771858Rel", "RectangularH3.LowDeficit.BAND.arm77_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm78/Band91ArmFast781858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast781858R", "RectangularH3.LowDeficit.BAND.ArmFast781858Nat", "RectangularH3.LowDeficit.BAND.ArmFast781858Q", "RectangularH3.LowDeficit.BAND.ArmFast781858Quo", "RectangularH3.LowDeficit.BAND.ArmFast781858X", "RectangularH3.LowDeficit.BAND.ArmFast781858Y", "RectangularH3.LowDeficit.BAND.ArmFast781858Weight", "RectangularH3.LowDeficit.BAND.ArmFast781858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858Packed", "RectangularH3.LowDeficit.BAND.ArmFast781858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858XRead", "RectangularH3.LowDeficit.BAND.ArmFast781858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858YRead", "_private.Band91ArmFast781858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast781858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast781858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast781858W", "RectangularH3.LowDeficit.BAND.ArmFast781858Word", "RectangularH3.LowDeficit.BAND.ArmFast781858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast781858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm78/Band91Arm78NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm78Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm78NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast781858NN", "RectangularH3.LowDeficit.BAND.nArm781818", "RectangularH3.LowDeficit.BAND.ArmFast781858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858Free", "RectangularH3.LowDeficit.BAND.ArmFast781858QQ", "RectangularH3.LowDeficit.BAND.ArmFast781858RR", "RectangularH3.LowDeficit.BAND.ArmFast781858U", "RectangularH3.LowDeficit.BAND.ArmFast781858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast781858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858Piv", "RectangularH3.LowDeficit.BAND.ArmFast781858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast781858Rel", "RectangularH3.LowDeficit.BAND.arm78_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW35Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW35Norm1858A", "RectangularH3.LowDeficit.BAND.BandW35Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW35Norm1858B", "RectangularH3.LowDeficit.BAND.BandW35Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW35Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW35Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW35Norm1858R", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW35Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW35Norm1858C", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW35Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW35Norm1858L", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW35Norm1858Pivot"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW35Norm1858Pivot._proof_1_1
