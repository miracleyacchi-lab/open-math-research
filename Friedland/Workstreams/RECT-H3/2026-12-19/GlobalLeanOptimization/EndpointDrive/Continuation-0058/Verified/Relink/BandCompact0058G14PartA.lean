import BandCompact0058G13
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW16Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW16Physical1858A", "RectangularH3.LowDeficit.BAND.BandW16Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW16Physical1858B", "RectangularH3.LowDeficit.BAND.BandW16Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW16Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW16Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW16Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW16Physical1858R", "RectangularH3.LowDeficit.BAND.BandW16Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW16Physical1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW16Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW16Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW16Donor1858FastRead"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm35/Band91ArmFast351858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast351858R", "RectangularH3.LowDeficit.BAND.ArmFast351858Nat", "RectangularH3.LowDeficit.BAND.ArmFast351858Q", "RectangularH3.LowDeficit.BAND.ArmFast351858Quo", "RectangularH3.LowDeficit.BAND.ArmFast351858X", "RectangularH3.LowDeficit.BAND.ArmFast351858Y", "RectangularH3.LowDeficit.BAND.ArmFast351858Weight", "RectangularH3.LowDeficit.BAND.ArmFast351858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858Packed", "RectangularH3.LowDeficit.BAND.ArmFast351858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858XRead", "RectangularH3.LowDeficit.BAND.ArmFast351858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858YRead", "_private.Band91ArmFast351858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast351858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast351858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast351858W", "RectangularH3.LowDeficit.BAND.ArmFast351858Word", "RectangularH3.LowDeficit.BAND.ArmFast351858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast351858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm35/Band91Arm35NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm35Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm35NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast351858NN", "RectangularH3.LowDeficit.BAND.nArm351818", "RectangularH3.LowDeficit.BAND.ArmFast351858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858Free", "RectangularH3.LowDeficit.BAND.ArmFast351858QQ", "RectangularH3.LowDeficit.BAND.ArmFast351858RR", "RectangularH3.LowDeficit.BAND.ArmFast351858U", "RectangularH3.LowDeficit.BAND.ArmFast351858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast351858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858Piv", "RectangularH3.LowDeficit.BAND.ArmFast351858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast351858Rel", "RectangularH3.LowDeficit.BAND.arm35_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm36/Band91ArmFast361858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast361858R", "RectangularH3.LowDeficit.BAND.ArmFast361858Nat", "RectangularH3.LowDeficit.BAND.ArmFast361858Q", "RectangularH3.LowDeficit.BAND.ArmFast361858Quo", "RectangularH3.LowDeficit.BAND.ArmFast361858X", "RectangularH3.LowDeficit.BAND.ArmFast361858Y", "RectangularH3.LowDeficit.BAND.ArmFast361858Weight", "RectangularH3.LowDeficit.BAND.ArmFast361858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858Packed", "RectangularH3.LowDeficit.BAND.ArmFast361858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858XRead", "RectangularH3.LowDeficit.BAND.ArmFast361858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858YRead", "_private.Band91ArmFast361858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast361858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast361858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast361858W", "RectangularH3.LowDeficit.BAND.ArmFast361858Word", "RectangularH3.LowDeficit.BAND.ArmFast361858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast361858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm36/Band91Arm36NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm36Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm36NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast361858NN", "RectangularH3.LowDeficit.BAND.nArm361818", "RectangularH3.LowDeficit.BAND.ArmFast361858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858Free", "RectangularH3.LowDeficit.BAND.ArmFast361858QQ", "RectangularH3.LowDeficit.BAND.ArmFast361858RR", "RectangularH3.LowDeficit.BAND.ArmFast361858U", "RectangularH3.LowDeficit.BAND.ArmFast361858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast361858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858Piv", "RectangularH3.LowDeficit.BAND.ArmFast361858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast361858Rel", "RectangularH3.LowDeficit.BAND.arm36_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm37/Band91ArmFast371858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast371858R", "RectangularH3.LowDeficit.BAND.ArmFast371858Nat", "RectangularH3.LowDeficit.BAND.ArmFast371858Q", "RectangularH3.LowDeficit.BAND.ArmFast371858Quo", "RectangularH3.LowDeficit.BAND.ArmFast371858X", "RectangularH3.LowDeficit.BAND.ArmFast371858Y", "RectangularH3.LowDeficit.BAND.ArmFast371858Weight", "RectangularH3.LowDeficit.BAND.ArmFast371858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858Packed", "RectangularH3.LowDeficit.BAND.ArmFast371858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858XRead", "RectangularH3.LowDeficit.BAND.ArmFast371858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858YRead", "_private.Band91ArmFast371858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast371858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast371858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast371858W", "RectangularH3.LowDeficit.BAND.ArmFast371858Word", "RectangularH3.LowDeficit.BAND.ArmFast371858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast371858AllPackedReads"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/FastArms/Arm37/Band91Arm37NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.arm37Index1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm37NativeKernel1818", "RectangularH3.LowDeficit.BAND.ArmFast371858NN", "RectangularH3.LowDeficit.BAND.nArm371818", "RectangularH3.LowDeficit.BAND.ArmFast371858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858Free", "RectangularH3.LowDeficit.BAND.ArmFast371858QQ", "RectangularH3.LowDeficit.BAND.ArmFast371858RR", "RectangularH3.LowDeficit.BAND.ArmFast371858U", "RectangularH3.LowDeficit.BAND.ArmFast371858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast371858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858Piv", "RectangularH3.LowDeficit.BAND.ArmFast371858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast371858Rel", "RectangularH3.LowDeficit.BAND.arm37_kernel_reconstruct1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window16VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W16Fresh1858", "RectangularH3.LowDeficit.BAND.band91W16OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W16OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W16OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W16Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W16Pick1858", "RectangularH3.LowDeficit.BAND.band91W16Slot1858", "RectangularH3.LowDeficit.BAND.band91W16Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16Support1858", "RectangularH3.LowDeficit.BAND.band91W16Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W16Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W16Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W16Weight1858", "RectangularH3.LowDeficit.BAND.band91W16V1858", "RectangularH3.LowDeficit.BAND.band91W16WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16WeightRead1858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/Band91Window16VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W16VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W16VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W16VRows01858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Norm1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW16Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW16Norm1858A", "RectangularH3.LowDeficit.BAND.BandW16Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW16Norm1858B", "RectangularH3.LowDeficit.BAND.BandW16Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW16Norm1858QWords", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW16Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW16Norm1858R", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Packed", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Exact"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-2159/Windows/BandW16Kernel1858Data.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW16Norm1858C", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Ix", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Kernel", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW16Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Norm1858FreeRows", "RectangularH3.LowDeficit.BAND.BandW16Norm1858L", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW16Norm1858Pivot"]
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

#print axioms RectangularH3.LowDeficit.BAND.BandW16Norm1858Pivot
