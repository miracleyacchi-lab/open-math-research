import BandCompact0058G13PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm34/Band91ArmFast341858Physical.olean"⟩
  let selected : List String := ["_private.Band91ArmFast341858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast341858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast341858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast341858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm34/Band91Arm34NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm34Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm34NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast341858NN", "RectangularH3.LowDeficit.BAND.nArm341818", "RectangularH3.LowDeficit.BAND.ArmFast341858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858Free", "RectangularH3.LowDeficit.BAND.ArmFast341858QQ", "RectangularH3.LowDeficit.BAND.ArmFast341858RR", "RectangularH3.LowDeficit.BAND.ArmFast341858U", "RectangularH3.LowDeficit.BAND.ArmFast341858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast341858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858Piv", "RectangularH3.LowDeficit.BAND.ArmFast341858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast341858Rel", "RectangularH3.LowDeficit.BAND.arm34_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window15VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W15Fresh1858", "RectangularH3.LowDeficit.BAND.band91W15OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W15OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W15OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W15Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W15Pick1858", "RectangularH3.LowDeficit.BAND.band91W15Slot1858", "RectangularH3.LowDeficit.BAND.band91W15Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15Support1858", "RectangularH3.LowDeficit.BAND.band91W15Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W15Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W15Weight1858", "RectangularH3.LowDeficit.BAND.band91W15V1858", "RectangularH3.LowDeficit.BAND.band91W15WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window15VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W15VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W15VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW15Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW15Norm1858A", "RectangularH3.LowDeficit.BAND.BandW15Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW15Norm1858B", "RectangularH3.LowDeficit.BAND.BandW15Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW15Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW15Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW15Norm1858R", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW15Norm1858C", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW15Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW15Norm1858L", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW15Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window15CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W15CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W15VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W15VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W15VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W15VExact1858", "RectangularH3.LowDeficit.BAND.band91W15CPhysical1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW15Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW15Kernel1858", "_private.BandW15Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW15Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW15Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window15Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W15Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W15Post1858", "RectangularH3.LowDeficit.BAND.band91_window15_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window15_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window15_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window15Carry1858", "RectangularH3.LowDeficit.BAND.band91_window15_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Read341858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW16Read341858AWords", "RectangularH3.LowDeficit.BAND.BandW16Read341858A", "RectangularH3.LowDeficit.BAND.BandW16Read341858BWords", "RectangularH3.LowDeficit.BAND.BandW16Read341858B", "RectangularH3.LowDeficit.BAND.BandW16Read341858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Read341858BWordRead", "RectangularH3.LowDeficit.BAND.BandW16Read341858QWords", "RectangularH3.LowDeficit.BAND.BandW16Read341858Q", "RectangularH3.LowDeficit.BAND.BandW16Read341858RWords", "RectangularH3.LowDeficit.BAND.BandW16Read341858R", "RectangularH3.LowDeficit.BAND.BandW16Read341858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Read341858Packed", "RectangularH3.LowDeficit.BAND.BandW16Read341858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window16OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W16OldReader1858", "RectangularH3.LowDeficit.BAND.band91W16OldReader1858A", "RectangularH3.LowDeficit.BAND.band91W16OldReader1858B._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16OldReader1858B", "RectangularH3.LowDeficit.BAND.band91W16OldReader1858Actual"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm107/Band91ArmFast1071858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast1071858R", "RectangularH3.LowDeficit.BAND.ArmFast1071858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1071858Q", "RectangularH3.LowDeficit.BAND.ArmFast1071858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1071858X", "RectangularH3.LowDeficit.BAND.ArmFast1071858Y", "RectangularH3.LowDeficit.BAND.ArmFast1071858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1071858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1071858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1071858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1071858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1071858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1071858YRead", "_private.Band91ArmFast1071858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1071858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1071858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1071858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1071858PhysicalExact"]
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
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1071858Physical
