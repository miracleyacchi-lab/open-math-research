import BandCompact0058G03
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window2OldReader1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W1PostLast1858", "RectangularH3.LowDeficit.BAND.band91W1SelectLast1858", "RectangularH3.LowDeficit.BAND.band91W1SelectLast1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2OldReader1858", "RectangularH3.LowDeficit.BAND.band91W2OldReaderA1858", "RectangularH3.LowDeficit.BAND.band91W2OldReaderA1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W2OldReaderB1858", "RectangularH3.LowDeficit.BAND.band91W2OldReaderB1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W2OldReaderPhysical1858"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm93/Band91ArmFast931858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast931858Nat", "RectangularH3.LowDeficit.BAND.ArmFast931858Packed", "RectangularH3.LowDeficit.BAND.ArmFast931858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast931858PhysicalExact", "RectangularH3.LowDeficit.BAND.ArmFast931858Q", "RectangularH3.LowDeficit.BAND.ArmFast931858Quo", "RectangularH3.LowDeficit.BAND.ArmFast931858R", "RectangularH3.LowDeficit.BAND.ArmFast931858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast931858Weight", "RectangularH3.LowDeficit.BAND.ArmFast931858X", "RectangularH3.LowDeficit.BAND.ArmFast931858XRead", "RectangularH3.LowDeficit.BAND.ArmFast931858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast931858Y", "RectangularH3.LowDeficit.BAND.ArmFast931858YRead", "RectangularH3.LowDeficit.BAND.ArmFast931858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast931858Physical", "_private.Band91ArmFast931858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast931858WeightRead"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW2Physical1858Fast1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.BandW2Physical1858A", "RectangularH3.LowDeficit.BAND.BandW2Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW2Physical1858B", "RectangularH3.LowDeficit.BAND.BandW2Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW2Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW2Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW2Physical1858Exact", "RectangularH3.LowDeficit.BAND.BandW2Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW2Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW2Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW2Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW2Physical1858R", "RectangularH3.LowDeficit.BAND.BandW2Physical1858RWords"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/BandW2Donor1858FastRead.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.bandW2Donor1858FastLabel", "RectangularH3.LowDeficit.BAND.bandW2Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW2Donor1858FastRead"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91ContiguousSupport1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91FreshLabel1858", "RectangularH3.LowDeficit.BAND.band91FreshLabel1858._proof_1", "RectangularH3.LowDeficit.BAND.band91FreshLabel1858._proof_2", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_4"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm5/Band91ArmFast51858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast51858AllPackedReads", "RectangularH3.LowDeficit.BAND.ArmFast51858Nat", "RectangularH3.LowDeficit.BAND.ArmFast51858Packed", "RectangularH3.LowDeficit.BAND.ArmFast51858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858Q", "RectangularH3.LowDeficit.BAND.ArmFast51858Quo", "RectangularH3.LowDeficit.BAND.ArmFast51858R", "RectangularH3.LowDeficit.BAND.ArmFast51858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast51858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast51858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858W", "RectangularH3.LowDeficit.BAND.ArmFast51858Weight", "RectangularH3.LowDeficit.BAND.ArmFast51858Word", "RectangularH3.LowDeficit.BAND.ArmFast51858X", "RectangularH3.LowDeficit.BAND.ArmFast51858XRead", "RectangularH3.LowDeficit.BAND.ArmFast51858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858Y", "RectangularH3.LowDeficit.BAND.ArmFast51858YRead", "RectangularH3.LowDeficit.BAND.ArmFast51858YRead._proof_1_1", "_private.Band91ArmFast51858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast51858WeightRead"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm5/Band91Arm5NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast51858Free", "RectangularH3.LowDeficit.BAND.ArmFast51858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858NN", "RectangularH3.LowDeficit.BAND.ArmFast51858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast51858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858Piv", "RectangularH3.LowDeficit.BAND.ArmFast51858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858QQ", "RectangularH3.LowDeficit.BAND.ArmFast51858RR", "RectangularH3.LowDeficit.BAND.ArmFast51858Rel", "RectangularH3.LowDeficit.BAND.ArmFast51858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast51858U", "RectangularH3.LowDeficit.BAND.arm5Index1818", "RectangularH3.LowDeficit.BAND.arm5_kernel_reconstruct1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm5NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm51818"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm6/Band91ArmFast61858Physical.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast61858AllPackedReads", "RectangularH3.LowDeficit.BAND.ArmFast61858Nat", "RectangularH3.LowDeficit.BAND.ArmFast61858Packed", "RectangularH3.LowDeficit.BAND.ArmFast61858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858Q", "RectangularH3.LowDeficit.BAND.ArmFast61858Quo", "RectangularH3.LowDeficit.BAND.ArmFast61858R", "RectangularH3.LowDeficit.BAND.ArmFast61858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast61858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast61858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858W", "RectangularH3.LowDeficit.BAND.ArmFast61858Weight", "RectangularH3.LowDeficit.BAND.ArmFast61858Word", "RectangularH3.LowDeficit.BAND.ArmFast61858X", "RectangularH3.LowDeficit.BAND.ArmFast61858XRead", "RectangularH3.LowDeficit.BAND.ArmFast61858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858Y", "RectangularH3.LowDeficit.BAND.ArmFast61858YRead", "RectangularH3.LowDeficit.BAND.ArmFast61858YRead._proof_1_1", "_private.Band91ArmFast61858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast61858WeightRead"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Arm6/Band91Arm6NativeKernel1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.ArmFast61858Free", "RectangularH3.LowDeficit.BAND.ArmFast61858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858NN", "RectangularH3.LowDeficit.BAND.ArmFast61858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast61858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858Piv", "RectangularH3.LowDeficit.BAND.ArmFast61858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858QQ", "RectangularH3.LowDeficit.BAND.ArmFast61858RR", "RectangularH3.LowDeficit.BAND.ArmFast61858Rel", "RectangularH3.LowDeficit.BAND.ArmFast61858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast61858U", "RectangularH3.LowDeficit.BAND.arm6Index1818", "RectangularH3.LowDeficit.BAND.arm6_kernel_reconstruct1818", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm6NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm61818"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window2VBase1858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W2Fresh1858", "RectangularH3.LowDeficit.BAND.band91W2OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W2OldWeight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W2OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W2Pick1858", "RectangularH3.LowDeficit.BAND.band91W2Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2Slot1858", "RectangularH3.LowDeficit.BAND.band91W2Support1858", "RectangularH3.LowDeficit.BAND.band91W2Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W2V1858", "RectangularH3.LowDeficit.BAND.band91W2Weight1858", "RectangularH3.LowDeficit.BAND.band91W2Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W2WeightRead1858", "RectangularH3.LowDeficit.BAND.band91W2WeightRead1858._proof_1_1"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window2VRows01858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W2VRows01858", "RectangularH3.LowDeficit.BAND.band91W2VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2VRows01858._proof_1_1"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91Window2VRows121858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91W2VRows121858", "RectangularH3.LowDeficit.BAND.band91W2VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W2VRows121858._proof_1_1"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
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
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg

#print axioms RectangularH3.LowDeficit.BAND.band91W2VRows121858._proof_1_1
