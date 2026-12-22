import BandCompact0058G08
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window9OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W9OldReader1858", "RectangularH3.LowDeficit.BAND.band91W9OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W9OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W9OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm100/Band91ArmFast1001858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1001858R", "RectangularH3.LowDeficit.BAND.ArmFast1001858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1001858Q", "RectangularH3.LowDeficit.BAND.ArmFast1001858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1001858X", "RectangularH3.LowDeficit.BAND.ArmFast1001858Y", "RectangularH3.LowDeficit.BAND.ArmFast1001858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1001858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1001858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1001858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1001858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1001858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1001858YRead", "_private.Band91ArmFast1001858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1001858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1001858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1001858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1001858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW9Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW9Physical1858A", "RectangularH3.LowDeficit.BAND.BandW9Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW9Physical1858B", "RectangularH3.LowDeficit.BAND.BandW9Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW9Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW9Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW9Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW9Physical1858R", "RectangularH3.LowDeficit.BAND.BandW9Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW9Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW9Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW9Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW9Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm20/Band91ArmFast201858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast201858R", "RectangularH3.LowDeficit.BAND.ArmFast201858Nat", "RectangularH3.LowDeficit.BAND.ArmFast201858Q", "RectangularH3.LowDeficit.BAND.ArmFast201858Quo", "RectangularH3.LowDeficit.BAND.ArmFast201858X", "RectangularH3.LowDeficit.BAND.ArmFast201858Y", "RectangularH3.LowDeficit.BAND.ArmFast201858Weight", "RectangularH3.LowDeficit.BAND.ArmFast201858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858Packed", "RectangularH3.LowDeficit.BAND.ArmFast201858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858XRead", "RectangularH3.LowDeficit.BAND.ArmFast201858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858YRead", "_private.Band91ArmFast201858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast201858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast201858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast201858W", "RectangularH3.LowDeficit.BAND.ArmFast201858Word", "RectangularH3.LowDeficit.BAND.ArmFast201858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast201858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm20/Band91Arm20NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm20Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm20NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast201858NN", "RectangularH3.LowDeficit.BAND.nArm201818", "RectangularH3.LowDeficit.BAND.ArmFast201858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858Free", "RectangularH3.LowDeficit.BAND.ArmFast201858QQ", "RectangularH3.LowDeficit.BAND.ArmFast201858RR", "RectangularH3.LowDeficit.BAND.ArmFast201858U", "RectangularH3.LowDeficit.BAND.ArmFast201858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast201858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858Piv", "RectangularH3.LowDeficit.BAND.ArmFast201858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast201858Rel", "RectangularH3.LowDeficit.BAND.arm20_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm21/Band91ArmFast211858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast211858R", "RectangularH3.LowDeficit.BAND.ArmFast211858Nat", "RectangularH3.LowDeficit.BAND.ArmFast211858Q", "RectangularH3.LowDeficit.BAND.ArmFast211858Quo", "RectangularH3.LowDeficit.BAND.ArmFast211858X", "RectangularH3.LowDeficit.BAND.ArmFast211858Y", "RectangularH3.LowDeficit.BAND.ArmFast211858Weight", "RectangularH3.LowDeficit.BAND.ArmFast211858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858Packed", "RectangularH3.LowDeficit.BAND.ArmFast211858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858XRead", "RectangularH3.LowDeficit.BAND.ArmFast211858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858YRead", "_private.Band91ArmFast211858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast211858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast211858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast211858W", "RectangularH3.LowDeficit.BAND.ArmFast211858Word", "RectangularH3.LowDeficit.BAND.ArmFast211858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast211858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm21/Band91Arm21NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm21Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm21NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast211858NN", "RectangularH3.LowDeficit.BAND.nArm211818", "RectangularH3.LowDeficit.BAND.ArmFast211858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858Free", "RectangularH3.LowDeficit.BAND.ArmFast211858QQ", "RectangularH3.LowDeficit.BAND.ArmFast211858RR", "RectangularH3.LowDeficit.BAND.ArmFast211858U", "RectangularH3.LowDeficit.BAND.ArmFast211858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast211858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858Piv", "RectangularH3.LowDeficit.BAND.ArmFast211858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast211858Rel", "RectangularH3.LowDeficit.BAND.arm21_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window9VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W9Fresh1858", "RectangularH3.LowDeficit.BAND.band91W9OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W9OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W9OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W9Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W9Pick1858", "RectangularH3.LowDeficit.BAND.band91W9Slot1858", "RectangularH3.LowDeficit.BAND.band91W9Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9Support1858", "RectangularH3.LowDeficit.BAND.band91W9Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W9Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W9Weight1858", "RectangularH3.LowDeficit.BAND.band91W9V1858", "RectangularH3.LowDeficit.BAND.band91W9WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/Band91Window9VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W9VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W9VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W9VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW9Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW9Norm1858A", "RectangularH3.LowDeficit.BAND.BandW9Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW9Norm1858B", "RectangularH3.LowDeficit.BAND.BandW9Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW9Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW9Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW9Norm1858R", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1949/BandW9Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW9Norm1858C", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW9Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW9Norm1858L", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW9Norm1858Pivot"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW9Norm1858Pivot
