import BandCompact0058G16PartAPart00A
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm43/Band91ArmFast431858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast431858R", "RectangularH3.LowDeficit.BAND.ArmFast431858Nat", "RectangularH3.LowDeficit.BAND.ArmFast431858Q", "RectangularH3.LowDeficit.BAND.ArmFast431858Quo", "RectangularH3.LowDeficit.BAND.ArmFast431858X", "RectangularH3.LowDeficit.BAND.ArmFast431858Y", "RectangularH3.LowDeficit.BAND.ArmFast431858Weight", "RectangularH3.LowDeficit.BAND.ArmFast431858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858Packed", "RectangularH3.LowDeficit.BAND.ArmFast431858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858XRead", "RectangularH3.LowDeficit.BAND.ArmFast431858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858YRead", "_private.Band91ArmFast431858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast431858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast431858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast431858W", "RectangularH3.LowDeficit.BAND.ArmFast431858Word", "RectangularH3.LowDeficit.BAND.ArmFast431858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast431858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm43/Band91Arm43NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm43Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm43NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast431858NN", "RectangularH3.LowDeficit.BAND.nArm431818", "RectangularH3.LowDeficit.BAND.ArmFast431858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858Free", "RectangularH3.LowDeficit.BAND.ArmFast431858QQ", "RectangularH3.LowDeficit.BAND.ArmFast431858RR", "RectangularH3.LowDeficit.BAND.ArmFast431858U", "RectangularH3.LowDeficit.BAND.ArmFast431858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast431858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858Piv", "RectangularH3.LowDeficit.BAND.ArmFast431858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast431858Rel", "RectangularH3.LowDeficit.BAND.arm43_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window19VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W19Fresh1858", "RectangularH3.LowDeficit.BAND.band91W19OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W19OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W19OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W19Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W19Pick1858", "RectangularH3.LowDeficit.BAND.band91W19Slot1858", "RectangularH3.LowDeficit.BAND.band91W19Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19Support1858", "RectangularH3.LowDeficit.BAND.band91W19Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W19Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W19Weight1858", "RectangularH3.LowDeficit.BAND.band91W19V1858", "RectangularH3.LowDeficit.BAND.band91W19WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window19VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W19VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W19VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W19VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW19Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW19Norm1858A", "RectangularH3.LowDeficit.BAND.BandW19Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW19Norm1858B", "RectangularH3.LowDeficit.BAND.BandW19Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW19Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW19Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW19Norm1858R", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW19Norm1858C", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW19Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW19Norm1858L", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Norm1858Pivot"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW19Norm1858Pivot
