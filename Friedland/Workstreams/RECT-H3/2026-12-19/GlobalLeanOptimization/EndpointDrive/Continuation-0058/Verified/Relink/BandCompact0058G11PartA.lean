import BandCompact0058G10
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/BandW11Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW11Kernel1858", "_private.BandW11Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW11Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW11Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-1949/Windows/Band91Window11Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W11Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W11Post1858", "RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858._proof_1_4", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window11Carry1858", "RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Read261858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW12Read261858AWords", "RectangularH3.LowDeficit.BAND.BandW12Read261858A", "RectangularH3.LowDeficit.BAND.BandW12Read261858BWords", "RectangularH3.LowDeficit.BAND.BandW12Read261858B", "RectangularH3.LowDeficit.BAND.BandW12Read261858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Read261858BWordRead", "RectangularH3.LowDeficit.BAND.BandW12Read261858QWords", "RectangularH3.LowDeficit.BAND.BandW12Read261858Q", "RectangularH3.LowDeficit.BAND.BandW12Read261858RWords", "RectangularH3.LowDeficit.BAND.BandW12Read261858R", "RectangularH3.LowDeficit.BAND.BandW12Read261858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Read261858Packed", "RectangularH3.LowDeficit.BAND.BandW12Read261858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12OldReader1858", "RectangularH3.LowDeficit.BAND.band91W12OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W12OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W12OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm103/Band91ArmFast1031858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1031858R", "RectangularH3.LowDeficit.BAND.ArmFast1031858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1031858Q", "RectangularH3.LowDeficit.BAND.ArmFast1031858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1031858X", "RectangularH3.LowDeficit.BAND.ArmFast1031858Y", "RectangularH3.LowDeficit.BAND.ArmFast1031858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1031858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1031858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1031858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1031858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1031858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1031858YRead", "_private.Band91ArmFast1031858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1031858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1031858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1031858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1031858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW12Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW12Physical1858A", "RectangularH3.LowDeficit.BAND.BandW12Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW12Physical1858B", "RectangularH3.LowDeficit.BAND.BandW12Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW12Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW12Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW12Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW12Physical1858R", "RectangularH3.LowDeficit.BAND.BandW12Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW12Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW12Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/BandW12Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW12Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW12Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW12Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm27/Band91ArmFast271858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast271858R", "RectangularH3.LowDeficit.BAND.ArmFast271858Nat", "RectangularH3.LowDeficit.BAND.ArmFast271858Q", "RectangularH3.LowDeficit.BAND.ArmFast271858Quo", "RectangularH3.LowDeficit.BAND.ArmFast271858X", "RectangularH3.LowDeficit.BAND.ArmFast271858Y", "RectangularH3.LowDeficit.BAND.ArmFast271858Weight", "RectangularH3.LowDeficit.BAND.ArmFast271858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858Packed", "RectangularH3.LowDeficit.BAND.ArmFast271858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858XRead", "RectangularH3.LowDeficit.BAND.ArmFast271858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858YRead", "_private.Band91ArmFast271858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast271858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast271858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast271858W", "RectangularH3.LowDeficit.BAND.ArmFast271858Word", "RectangularH3.LowDeficit.BAND.ArmFast271858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast271858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm27/Band91Arm27NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm27Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm27NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast271858NN", "RectangularH3.LowDeficit.BAND.nArm271818", "RectangularH3.LowDeficit.BAND.ArmFast271858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858Free", "RectangularH3.LowDeficit.BAND.ArmFast271858QQ", "RectangularH3.LowDeficit.BAND.ArmFast271858RR", "RectangularH3.LowDeficit.BAND.ArmFast271858U", "RectangularH3.LowDeficit.BAND.ArmFast271858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast271858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858Piv", "RectangularH3.LowDeficit.BAND.ArmFast271858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast271858Rel", "RectangularH3.LowDeficit.BAND.arm27_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm28/Band91ArmFast281858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast281858R", "RectangularH3.LowDeficit.BAND.ArmFast281858Nat", "RectangularH3.LowDeficit.BAND.ArmFast281858Q", "RectangularH3.LowDeficit.BAND.ArmFast281858Quo", "RectangularH3.LowDeficit.BAND.ArmFast281858X", "RectangularH3.LowDeficit.BAND.ArmFast281858Y", "RectangularH3.LowDeficit.BAND.ArmFast281858Weight", "RectangularH3.LowDeficit.BAND.ArmFast281858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858Packed", "RectangularH3.LowDeficit.BAND.ArmFast281858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858XRead", "RectangularH3.LowDeficit.BAND.ArmFast281858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858YRead", "_private.Band91ArmFast281858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast281858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast281858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast281858W", "RectangularH3.LowDeficit.BAND.ArmFast281858Word", "RectangularH3.LowDeficit.BAND.ArmFast281858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast281858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/FastArms/Arm28/Band91Arm28NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm28Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm28NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast281858NN", "RectangularH3.LowDeficit.BAND.nArm281818", "RectangularH3.LowDeficit.BAND.ArmFast281858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858Free", "RectangularH3.LowDeficit.BAND.ArmFast281858QQ", "RectangularH3.LowDeficit.BAND.ArmFast281858RR", "RectangularH3.LowDeficit.BAND.ArmFast281858U", "RectangularH3.LowDeficit.BAND.ArmFast281858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast281858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858Piv", "RectangularH3.LowDeficit.BAND.ArmFast281858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast281858Rel", "RectangularH3.LowDeficit.BAND.arm28_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2033/Windows/Band91Window12VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W12Fresh1858", "RectangularH3.LowDeficit.BAND.band91W12OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W12OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W12Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12Pick1858", "RectangularH3.LowDeficit.BAND.band91W12Slot1858", "RectangularH3.LowDeficit.BAND.band91W12Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12Support1858", "RectangularH3.LowDeficit.BAND.band91W12Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W12Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W12Weight1858", "RectangularH3.LowDeficit.BAND.band91W12V1858", "RectangularH3.LowDeficit.BAND.band91W12WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W12WeightRead1858"]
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

#print axioms RectangularH3.LowDeficit.BAND.band91W12WeightRead1858
