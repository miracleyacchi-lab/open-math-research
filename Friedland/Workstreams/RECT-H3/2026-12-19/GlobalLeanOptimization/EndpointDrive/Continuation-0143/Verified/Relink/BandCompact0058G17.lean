import BandCompact0058G17PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm46/Band91ArmFast461858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast461858R", "RectangularH3.LowDeficit.BAND.ArmFast461858Nat", "RectangularH3.LowDeficit.BAND.ArmFast461858Q", "RectangularH3.LowDeficit.BAND.ArmFast461858Quo", "RectangularH3.LowDeficit.BAND.ArmFast461858X", "RectangularH3.LowDeficit.BAND.ArmFast461858Y", "RectangularH3.LowDeficit.BAND.ArmFast461858Weight", "RectangularH3.LowDeficit.BAND.ArmFast461858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858Packed", "RectangularH3.LowDeficit.BAND.ArmFast461858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858XRead", "RectangularH3.LowDeficit.BAND.ArmFast461858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858YRead", "_private.Band91ArmFast461858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast461858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast461858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast461858W", "RectangularH3.LowDeficit.BAND.ArmFast461858Word", "RectangularH3.LowDeficit.BAND.ArmFast461858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast461858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm46/Band91Arm46NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm46Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm46NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast461858NN", "RectangularH3.LowDeficit.BAND.nArm461818", "RectangularH3.LowDeficit.BAND.ArmFast461858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858Free", "RectangularH3.LowDeficit.BAND.ArmFast461858QQ", "RectangularH3.LowDeficit.BAND.ArmFast461858RR", "RectangularH3.LowDeficit.BAND.ArmFast461858U", "RectangularH3.LowDeficit.BAND.ArmFast461858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast461858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858Piv", "RectangularH3.LowDeficit.BAND.ArmFast461858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast461858Rel", "RectangularH3.LowDeficit.BAND.arm46_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm47/Band91ArmFast471858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast471858R", "RectangularH3.LowDeficit.BAND.ArmFast471858Nat", "RectangularH3.LowDeficit.BAND.ArmFast471858Q", "RectangularH3.LowDeficit.BAND.ArmFast471858Quo", "RectangularH3.LowDeficit.BAND.ArmFast471858X", "RectangularH3.LowDeficit.BAND.ArmFast471858Y", "RectangularH3.LowDeficit.BAND.ArmFast471858Weight", "RectangularH3.LowDeficit.BAND.ArmFast471858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858Packed", "RectangularH3.LowDeficit.BAND.ArmFast471858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858XRead", "RectangularH3.LowDeficit.BAND.ArmFast471858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858YRead", "_private.Band91ArmFast471858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast471858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast471858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast471858W", "RectangularH3.LowDeficit.BAND.ArmFast471858Word", "RectangularH3.LowDeficit.BAND.ArmFast471858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast471858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm47/Band91Arm47NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm47Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm47NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast471858NN", "RectangularH3.LowDeficit.BAND.nArm471818", "RectangularH3.LowDeficit.BAND.ArmFast471858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858Free", "RectangularH3.LowDeficit.BAND.ArmFast471858QQ", "RectangularH3.LowDeficit.BAND.ArmFast471858RR", "RectangularH3.LowDeficit.BAND.ArmFast471858U", "RectangularH3.LowDeficit.BAND.ArmFast471858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast471858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858Piv", "RectangularH3.LowDeficit.BAND.ArmFast471858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast471858Rel", "RectangularH3.LowDeficit.BAND.arm47_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window21VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W21Fresh1858", "RectangularH3.LowDeficit.BAND.band91W21OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W21OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W21OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W21Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W21Pick1858", "RectangularH3.LowDeficit.BAND.band91W21Slot1858", "RectangularH3.LowDeficit.BAND.band91W21Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21Support1858", "RectangularH3.LowDeficit.BAND.band91W21Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W21Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W21Weight1858", "RectangularH3.LowDeficit.BAND.band91W21V1858", "RectangularH3.LowDeficit.BAND.band91W21WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window21VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W21VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W21VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW21Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW21Norm1858A", "RectangularH3.LowDeficit.BAND.BandW21Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW21Norm1858B", "RectangularH3.LowDeficit.BAND.BandW21Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW21Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW21Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW21Norm1858R", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW21Norm1858C", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW21Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW21Norm1858L", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW21Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window21CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W21CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W21VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W21VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W21VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W21VExact1858", "RectangularH3.LowDeficit.BAND.band91W21CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW21Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW21Kernel1858", "_private.BandW21Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW21Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW21Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window21Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W21Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W21Post1858", "RectangularH3.LowDeficit.BAND.band91_window21_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window21_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window21_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window21Carry1858", "RectangularH3.LowDeficit.BAND.band91_window21_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91SecondBlockExit2033.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91_second_block_zero2033._proof_1_1", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91SecondBlockExit2033", "RectangularH3.LowDeficit.BAND.band91_second_block_zero2033"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91SecondBlockExit2033
