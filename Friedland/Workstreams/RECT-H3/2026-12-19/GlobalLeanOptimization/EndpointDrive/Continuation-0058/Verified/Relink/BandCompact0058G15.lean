import BandCompact0058G15PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm40/Band91ArmFast401858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast401858R", "RectangularH3.LowDeficit.BAND.ArmFast401858Nat", "RectangularH3.LowDeficit.BAND.ArmFast401858Q", "RectangularH3.LowDeficit.BAND.ArmFast401858Quo", "RectangularH3.LowDeficit.BAND.ArmFast401858X", "RectangularH3.LowDeficit.BAND.ArmFast401858Y", "RectangularH3.LowDeficit.BAND.ArmFast401858Weight", "RectangularH3.LowDeficit.BAND.ArmFast401858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858Packed", "RectangularH3.LowDeficit.BAND.ArmFast401858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858XRead", "RectangularH3.LowDeficit.BAND.ArmFast401858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858YRead", "_private.Band91ArmFast401858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast401858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast401858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast401858W", "RectangularH3.LowDeficit.BAND.ArmFast401858Word", "RectangularH3.LowDeficit.BAND.ArmFast401858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast401858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm40/Band91Arm40NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm40Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm40NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast401858NN", "RectangularH3.LowDeficit.BAND.nArm401818", "RectangularH3.LowDeficit.BAND.ArmFast401858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858Free", "RectangularH3.LowDeficit.BAND.ArmFast401858QQ", "RectangularH3.LowDeficit.BAND.ArmFast401858RR", "RectangularH3.LowDeficit.BAND.ArmFast401858U", "RectangularH3.LowDeficit.BAND.ArmFast401858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast401858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858Piv", "RectangularH3.LowDeficit.BAND.ArmFast401858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast401858Rel", "RectangularH3.LowDeficit.BAND.arm40_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm41/Band91ArmFast411858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast411858R", "RectangularH3.LowDeficit.BAND.ArmFast411858Nat", "RectangularH3.LowDeficit.BAND.ArmFast411858Q", "RectangularH3.LowDeficit.BAND.ArmFast411858Quo", "RectangularH3.LowDeficit.BAND.ArmFast411858X", "RectangularH3.LowDeficit.BAND.ArmFast411858Y", "RectangularH3.LowDeficit.BAND.ArmFast411858Weight", "RectangularH3.LowDeficit.BAND.ArmFast411858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858Packed", "RectangularH3.LowDeficit.BAND.ArmFast411858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858XRead", "RectangularH3.LowDeficit.BAND.ArmFast411858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858YRead", "_private.Band91ArmFast411858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast411858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast411858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast411858W", "RectangularH3.LowDeficit.BAND.ArmFast411858Word", "RectangularH3.LowDeficit.BAND.ArmFast411858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast411858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm41/Band91Arm41NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm41Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm41NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast411858NN", "RectangularH3.LowDeficit.BAND.nArm411818", "RectangularH3.LowDeficit.BAND.ArmFast411858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858Free", "RectangularH3.LowDeficit.BAND.ArmFast411858QQ", "RectangularH3.LowDeficit.BAND.ArmFast411858RR", "RectangularH3.LowDeficit.BAND.ArmFast411858U", "RectangularH3.LowDeficit.BAND.ArmFast411858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast411858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858Piv", "RectangularH3.LowDeficit.BAND.ArmFast411858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast411858Rel", "RectangularH3.LowDeficit.BAND.arm41_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window18VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W18Fresh1858", "RectangularH3.LowDeficit.BAND.band91W18OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W18OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W18OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W18Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W18Pick1858", "RectangularH3.LowDeficit.BAND.band91W18Slot1858", "RectangularH3.LowDeficit.BAND.band91W18Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18Support1858", "RectangularH3.LowDeficit.BAND.band91W18Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W18Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W18Weight1858", "RectangularH3.LowDeficit.BAND.band91W18V1858", "RectangularH3.LowDeficit.BAND.band91W18WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window18VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W18VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W18VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW18Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW18Norm1858A", "RectangularH3.LowDeficit.BAND.BandW18Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW18Norm1858B", "RectangularH3.LowDeficit.BAND.BandW18Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW18Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW18Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW18Norm1858R", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW18Norm1858C", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW18Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW18Norm1858L", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW18Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window18CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W18CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W18VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W18VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W18VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W18VExact1858", "RectangularH3.LowDeficit.BAND.band91W18CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW18Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW18Kernel1858", "_private.BandW18Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW18Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW18Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window18Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W18Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W18Post1858", "RectangularH3.LowDeficit.BAND.band91_window18_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window18_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window18_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window18Carry1858", "RectangularH3.LowDeficit.BAND.band91_window18_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW19Read411858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW19Read411858AWords", "RectangularH3.LowDeficit.BAND.BandW19Read411858A", "RectangularH3.LowDeficit.BAND.BandW19Read411858BWords", "RectangularH3.LowDeficit.BAND.BandW19Read411858B", "RectangularH3.LowDeficit.BAND.BandW19Read411858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Read411858BWordRead", "RectangularH3.LowDeficit.BAND.BandW19Read411858QWords", "RectangularH3.LowDeficit.BAND.BandW19Read411858Q", "RectangularH3.LowDeficit.BAND.BandW19Read411858RWords", "RectangularH3.LowDeficit.BAND.BandW19Read411858R", "RectangularH3.LowDeficit.BAND.BandW19Read411858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW19Read411858Packed", "RectangularH3.LowDeficit.BAND.BandW19Read411858Exact"]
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
#print axioms RectangularH3.LowDeficit.BAND.BandW19Read411858Packed._proof_1_1
