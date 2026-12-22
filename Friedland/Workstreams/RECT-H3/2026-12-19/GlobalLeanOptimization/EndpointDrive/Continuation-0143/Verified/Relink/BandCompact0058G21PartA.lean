import BandCompact0058G20
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm58/Band91Arm58NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm58Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm58NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast581858NN", "RectangularH3.LowDeficit.BAND.nArm581818", "RectangularH3.LowDeficit.BAND.ArmFast581858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858Free", "RectangularH3.LowDeficit.BAND.ArmFast581858QQ", "RectangularH3.LowDeficit.BAND.ArmFast581858RR", "RectangularH3.LowDeficit.BAND.ArmFast581858U", "RectangularH3.LowDeficit.BAND.ArmFast581858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast581858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858Piv", "RectangularH3.LowDeficit.BAND.ArmFast581858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast581858Rel", "RectangularH3.LowDeficit.BAND.arm58_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW26Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW26Norm1858A", "RectangularH3.LowDeficit.BAND.BandW26Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW26Norm1858B", "RectangularH3.LowDeficit.BAND.BandW26Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW26Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW26Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW26Norm1858R", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW26Norm1858C", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW26Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW26Norm1858L", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW26Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W26CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W26Fresh1858", "RectangularH3.LowDeficit.BAND.band91W26OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W26OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W26Slot1858", "RectangularH3.LowDeficit.BAND.band91W26Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W26Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W26Weight1858", "RectangularH3.LowDeficit.BAND.band91W26V1858", "RectangularH3.LowDeficit.BAND.band91W26VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W26VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W26VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W26VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26VRows01858", "RectangularH3.LowDeficit.BAND.band91W26VExact1858", "RectangularH3.LowDeficit.BAND.band91W26CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W26OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W26Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W26Pick1858", "RectangularH3.LowDeficit.BAND.band91W26Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26Support1858", "RectangularH3.LowDeficit.BAND.band91W26WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W26WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW26Kernel1858", "_private.BandW26Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW26Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW26Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W26Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W26Post1858", "RectangularH3.LowDeficit.BAND.band91_window26_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window26_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window26_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window26Carry1858", "RectangularH3.LowDeficit.BAND.band91_window26_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Read581858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW27Read581858AWords", "RectangularH3.LowDeficit.BAND.BandW27Read581858A", "RectangularH3.LowDeficit.BAND.BandW27Read581858BWords", "RectangularH3.LowDeficit.BAND.BandW27Read581858B", "RectangularH3.LowDeficit.BAND.BandW27Read581858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Read581858BWordRead", "RectangularH3.LowDeficit.BAND.BandW27Read581858QWords", "RectangularH3.LowDeficit.BAND.BandW27Read581858Q", "RectangularH3.LowDeficit.BAND.BandW27Read581858RWords", "RectangularH3.LowDeficit.BAND.BandW27Read581858R", "RectangularH3.LowDeficit.BAND.BandW27Read581858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Read581858Packed", "RectangularH3.LowDeficit.BAND.BandW27Read581858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W27OldReader1858", "RectangularH3.LowDeficit.BAND.band91W27OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W27OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W27OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W27OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm118/Band91ArmFast1181858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1181858R", "RectangularH3.LowDeficit.BAND.ArmFast1181858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1181858Q", "RectangularH3.LowDeficit.BAND.ArmFast1181858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1181858X", "RectangularH3.LowDeficit.BAND.ArmFast1181858Y", "RectangularH3.LowDeficit.BAND.ArmFast1181858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1181858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1181858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1181858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1181858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1181858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1181858YRead", "_private.Band91ArmFast1181858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1181858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1181858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1181858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1181858PhysicalExact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW27Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW27Physical1858A", "RectangularH3.LowDeficit.BAND.BandW27Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW27Physical1858B", "RectangularH3.LowDeficit.BAND.BandW27Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW27Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW27Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW27Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW27Physical1858R", "RectangularH3.LowDeficit.BAND.BandW27Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW27Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW27Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW27Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW27Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW27Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm59/Band91ArmFast591858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast591858R", "RectangularH3.LowDeficit.BAND.ArmFast591858Nat", "RectangularH3.LowDeficit.BAND.ArmFast591858Q", "RectangularH3.LowDeficit.BAND.ArmFast591858Quo", "RectangularH3.LowDeficit.BAND.ArmFast591858X", "RectangularH3.LowDeficit.BAND.ArmFast591858Y", "RectangularH3.LowDeficit.BAND.ArmFast591858Weight", "RectangularH3.LowDeficit.BAND.ArmFast591858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858Packed", "RectangularH3.LowDeficit.BAND.ArmFast591858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858XRead", "RectangularH3.LowDeficit.BAND.ArmFast591858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858YRead", "_private.Band91ArmFast591858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast591858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast591858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast591858W", "RectangularH3.LowDeficit.BAND.ArmFast591858Word", "RectangularH3.LowDeficit.BAND.ArmFast591858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast591858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast591858AllPackedReads"]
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

#print axioms RectangularH3.LowDeficit.BAND.ArmFast591858AllPackedReads
