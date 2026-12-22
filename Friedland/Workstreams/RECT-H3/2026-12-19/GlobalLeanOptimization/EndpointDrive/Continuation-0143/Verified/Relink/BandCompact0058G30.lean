import BandCompact0058G30PartA
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW41Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW41Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW41Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm90/Band91ArmFast901858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast901858R", "RectangularH3.LowDeficit.BAND.ArmFast901858Nat", "RectangularH3.LowDeficit.BAND.ArmFast901858Q", "RectangularH3.LowDeficit.BAND.ArmFast901858Quo", "RectangularH3.LowDeficit.BAND.ArmFast901858X", "RectangularH3.LowDeficit.BAND.ArmFast901858Y", "RectangularH3.LowDeficit.BAND.ArmFast901858Weight", "RectangularH3.LowDeficit.BAND.ArmFast901858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858Packed", "RectangularH3.LowDeficit.BAND.ArmFast901858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858XRead", "RectangularH3.LowDeficit.BAND.ArmFast901858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858YRead", "_private.Band91ArmFast901858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast901858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast901858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast901858W", "RectangularH3.LowDeficit.BAND.ArmFast901858Word", "RectangularH3.LowDeficit.BAND.ArmFast901858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast901858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm90/Band91Arm90NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm90Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm90NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast901858NN", "RectangularH3.LowDeficit.BAND.nArm901818", "RectangularH3.LowDeficit.BAND.ArmFast901858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858Free", "RectangularH3.LowDeficit.BAND.ArmFast901858QQ", "RectangularH3.LowDeficit.BAND.ArmFast901858RR", "RectangularH3.LowDeficit.BAND.ArmFast901858U", "RectangularH3.LowDeficit.BAND.ArmFast901858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast901858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858Piv", "RectangularH3.LowDeficit.BAND.ArmFast901858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast901858Rel", "RectangularH3.LowDeficit.BAND.arm90_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW41Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW41Norm1858A", "RectangularH3.LowDeficit.BAND.BandW41Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW41Norm1858B", "RectangularH3.LowDeficit.BAND.BandW41Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW41Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW41Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW41Norm1858R", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW41Norm1858C", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW41Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW41Norm1858L", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW41Norm1858Pivot"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window41CActual1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W41CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41CLiterals1858", "RectangularH3.LowDeficit.BAND.band91W41Fresh1858", "RectangularH3.LowDeficit.BAND.band91W41OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W41OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W41Slot1858", "RectangularH3.LowDeficit.BAND.band91W41Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W41Weight1858", "RectangularH3.LowDeficit.BAND.band91W41V1858", "RectangularH3.LowDeficit.BAND.band91W41VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W41VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W41VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W41VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41VRows01858", "RectangularH3.LowDeficit.BAND.band91W41VExact1858", "RectangularH3.LowDeficit.BAND.band91W41CPhysical1858", "RectangularH3.LowDeficit.BAND.band91W41OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W41Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W41Pick1858", "RectangularH3.LowDeficit.BAND.band91W41Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41Support1858", "RectangularH3.LowDeficit.BAND.band91W41WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W41WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW41Kernel1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW41Kernel1858", "_private.BandW41Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW41Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW41Kernel1858Reconstruct"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window41Carry1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W41Post1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W41Post1858", "RectangularH3.LowDeficit.BAND.band91_window41_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window41_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window41_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window41Carry1858", "RectangularH3.LowDeficit.BAND.band91_window41_actual_carry1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Block4Exit2159.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Block4Exit2159", "RectangularH3.LowDeficit.BAND.band91_block4_zero_2159"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-2333/Band91Final/Band91AllFourBlocks2333.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91_grid2333"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-link-0013/Band91Integration/Singleton/Band91SingletonSupply0013.olean"⟩
  let selected : List String := ["RectangularH3.Backwards107.band91Hit0013", "RectangularH3.Backwards107.band91_singleton_grid_supply0013._proof_1_1", "RectangularH3.Backwards107.band91_singleton_grid_supply0013"]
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
#print axioms RectangularH3.Backwards107.band91_singleton_grid_supply0013
