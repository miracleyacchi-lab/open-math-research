import BandCompact0058G28PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm83/Band91ArmFast831858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast831858R", "RectangularH3.LowDeficit.BAND.ArmFast831858Nat", "RectangularH3.LowDeficit.BAND.ArmFast831858Q", "RectangularH3.LowDeficit.BAND.ArmFast831858Quo", "RectangularH3.LowDeficit.BAND.ArmFast831858X", "RectangularH3.LowDeficit.BAND.ArmFast831858Y", "RectangularH3.LowDeficit.BAND.ArmFast831858Weight", "RectangularH3.LowDeficit.BAND.ArmFast831858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858Packed", "RectangularH3.LowDeficit.BAND.ArmFast831858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858XRead", "RectangularH3.LowDeficit.BAND.ArmFast831858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858YRead", "_private.Band91ArmFast831858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast831858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast831858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast831858W", "RectangularH3.LowDeficit.BAND.ArmFast831858Word", "RectangularH3.LowDeficit.BAND.ArmFast831858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast831858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm83/Band91Arm83NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm83Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm83NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast831858NN", "RectangularH3.LowDeficit.BAND.nArm831818", "RectangularH3.LowDeficit.BAND.ArmFast831858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858Free", "RectangularH3.LowDeficit.BAND.ArmFast831858QQ", "RectangularH3.LowDeficit.BAND.ArmFast831858RR", "RectangularH3.LowDeficit.BAND.ArmFast831858U", "RectangularH3.LowDeficit.BAND.ArmFast831858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast831858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858Piv", "RectangularH3.LowDeficit.BAND.ArmFast831858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast831858Rel", "RectangularH3.LowDeficit.BAND.arm83_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm84/Band91ArmFast841858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast841858R", "RectangularH3.LowDeficit.BAND.ArmFast841858Nat", "RectangularH3.LowDeficit.BAND.ArmFast841858Q", "RectangularH3.LowDeficit.BAND.ArmFast841858Quo", "RectangularH3.LowDeficit.BAND.ArmFast841858X", "RectangularH3.LowDeficit.BAND.ArmFast841858Y", "RectangularH3.LowDeficit.BAND.ArmFast841858Weight", "RectangularH3.LowDeficit.BAND.ArmFast841858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858Packed", "RectangularH3.LowDeficit.BAND.ArmFast841858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858XRead", "RectangularH3.LowDeficit.BAND.ArmFast841858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858YRead", "_private.Band91ArmFast841858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast841858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast841858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast841858W", "RectangularH3.LowDeficit.BAND.ArmFast841858Word", "RectangularH3.LowDeficit.BAND.ArmFast841858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast841858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm84/Band91Arm84NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm84Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm84NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast841858NN", "RectangularH3.LowDeficit.BAND.nArm841818", "RectangularH3.LowDeficit.BAND.ArmFast841858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858Free", "RectangularH3.LowDeficit.BAND.ArmFast841858QQ", "RectangularH3.LowDeficit.BAND.ArmFast841858RR", "RectangularH3.LowDeficit.BAND.ArmFast841858U", "RectangularH3.LowDeficit.BAND.ArmFast841858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast841858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858Piv", "RectangularH3.LowDeficit.BAND.ArmFast841858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast841858Rel", "RectangularH3.LowDeficit.BAND.arm84_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm85/Band91ArmFast851858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast851858R", "RectangularH3.LowDeficit.BAND.ArmFast851858Nat", "RectangularH3.LowDeficit.BAND.ArmFast851858Q", "RectangularH3.LowDeficit.BAND.ArmFast851858Quo", "RectangularH3.LowDeficit.BAND.ArmFast851858X", "RectangularH3.LowDeficit.BAND.ArmFast851858Y", "RectangularH3.LowDeficit.BAND.ArmFast851858Weight", "RectangularH3.LowDeficit.BAND.ArmFast851858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858Packed", "RectangularH3.LowDeficit.BAND.ArmFast851858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858XRead", "RectangularH3.LowDeficit.BAND.ArmFast851858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858YRead", "_private.Band91ArmFast851858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast851858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast851858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast851858W", "RectangularH3.LowDeficit.BAND.ArmFast851858Word", "RectangularH3.LowDeficit.BAND.ArmFast851858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast851858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm85/Band91Arm85NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm85Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm85NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast851858NN", "RectangularH3.LowDeficit.BAND.nArm851818", "RectangularH3.LowDeficit.BAND.ArmFast851858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858Free", "RectangularH3.LowDeficit.BAND.ArmFast851858QQ", "RectangularH3.LowDeficit.BAND.ArmFast851858RR", "RectangularH3.LowDeficit.BAND.ArmFast851858U", "RectangularH3.LowDeficit.BAND.ArmFast851858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast851858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858Piv", "RectangularH3.LowDeficit.BAND.ArmFast851858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast851858Rel", "RectangularH3.LowDeficit.BAND.arm85_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window38VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W38Fresh1858", "RectangularH3.LowDeficit.BAND.band91W38OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W38OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W38OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W38Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W38Pick1858", "RectangularH3.LowDeficit.BAND.band91W38Slot1858", "RectangularH3.LowDeficit.BAND.band91W38Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38Support1858", "RectangularH3.LowDeficit.BAND.band91W38Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W38Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W38Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W38Weight1858", "RectangularH3.LowDeficit.BAND.band91W38V1858", "RectangularH3.LowDeficit.BAND.band91W38WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window38VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W38VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W38VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW38Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW38Norm1858A", "RectangularH3.LowDeficit.BAND.BandW38Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW38Norm1858B", "RectangularH3.LowDeficit.BAND.BandW38Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW38Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW38Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW38Norm1858R", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW38Norm1858C", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW38Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW38Norm1858L", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW38Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window38CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W38CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W38VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W38VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W38VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W38VExact1858", "RectangularH3.LowDeficit.BAND.band91W38CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW38Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW38Kernel1858", "_private.BandW38Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW38Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW38Kernel1858Reconstruct"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW38Kernel1858
