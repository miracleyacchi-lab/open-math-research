import BandNormalizedKernelBridge1200
import PackedMatMul1312
import Band91InitialThreeState1818
import Lean.Elab.Command
import Lean.AddDecl
import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91PhysicalDonorArms1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91_actual_donor_arms1818", "RectangularH3.LowDeficit.BAND.band91_actual_donor_arms1818._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_actual_donor_arms1818._proof_1_2", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91PhysicalDonorArms1818", "_private.Band91PhysicalDonorArms1818.0.RectangularH3.LowDeficit.BAND.band91_weighted_reorder1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Lag0Support1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91WinDonor1818", "RectangularH3.LowDeficit.BAND.band91WinDonor1818._proof_1", "RectangularH3.LowDeficit.BAND.band91WinDonor1818._proof_2", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_cross_block_zero1818", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_cross_block_zero1818._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_off_block1818", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_off_block1818._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_off_block1818._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_off_block1818._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_lag0_coordZ_off_block1818._proof_1_4", "RectangularH3.LowDeficit.BAND.band91_lag0_window_in_block1818", "RectangularH3.LowDeficit.BAND.band91_lag0_window_in_block1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-root-1858/Band91Glue/Band91BlockSystemR41858.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.Band91Coeff1858", "RectangularH3.LowDeficit.BAND.Band91CoeffSystem1858", "RectangularH3.LowDeficit.BAND.Band91CoeffSystem1858._proof_1", "RectangularH3.LowDeficit.BAND.band91BlockVector1858", "RectangularH3.LowDeficit.BAND.band91_actual_coeff_system1858", "RectangularH3.LowDeficit.BAND.band91_block_coeff_system1858", "RectangularH3.LowDeficit.BAND.band91_block_coeff_system1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_grid_of_four_coeff_blocks1858", "RectangularH3.LowDeficit.BAND.band91_grid_of_four_coeff_blocks1858._proof_1_1", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91BlockSystemR41858"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0PhysicalFirst1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91ArmRow0Cached1818", "RectangularH3.LowDeficit.BAND.donor91ArmRow0Cached1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91ArmRow0_packed_literal1818", "RectangularH3.LowDeficit.BAND.donor91ArmRow0_packed_literal1818._proof_1_1", "RectangularH3.LowDeficit.BAND.donor91YCached1818", "RectangularH3.LowDeficit.BAND.donor91Y_exact1818", "RectangularH3.LowDeficit.BAND.donor91Y_exact1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0DonorData1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91ArmCached1818", "RectangularH3.LowDeficit.BAND.donor91ArmCached1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91ArmCached1818._proof_2", "RectangularH3.LowDeficit.BAND.donor91ArmCached1818._proof_3", "RectangularH3.LowDeficit.BAND.donor91ArmCached1818._proof_4", "RectangularH3.LowDeficit.BAND.donor91ArmCached_eq1818", "RectangularH3.LowDeficit.BAND.donor91ArmWord0_cached1818", "RectangularH3.LowDeficit.BAND.donor91ArmWord1818", "RectangularH3.LowDeficit.BAND.donor91ArmWords1818", "RectangularH3.LowDeficit.BAND.donor91XCached1818", "RectangularH3.LowDeficit.BAND.donor91X_exact1818", "RectangularH3.LowDeficit.BAND.donor91X_exact1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0DonorRead1To61818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91_read_1_6_1818", "RectangularH3.LowDeficit.BAND.donor91_read_1_6_1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91_read_1_6_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0DonorRead7To121818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91_read_7_12_1818", "RectangularH3.LowDeficit.BAND.donor91_read_7_12_1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91_read_7_12_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0DonorRead13To181818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91_read_13_18_1818", "RectangularH3.LowDeficit.BAND.donor91_read_13_18_1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91_read_13_18_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0DonorRead19To231818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91_read_19_23_1818", "RectangularH3.LowDeficit.BAND.donor91_read_19_23_1818._proof_1", "RectangularH3.LowDeficit.BAND.donor91_read_19_23_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0AllDonorRead1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_1", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_10", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_11", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_12", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_2", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_3", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_4", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_5", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_6", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_7", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_8", "RectangularH3.LowDeficit.BAND.donor91_allCachedWords1818._proof_1_9", "RectangularH3.LowDeficit.BAND.donor91_allPhysicalWords1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0WeightedBlock1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.betaWindow01818", "RectangularH3.LowDeficit.BAND.win0Row0A1818", "RectangularH3.LowDeficit.BAND.win0Row0Q1818", "RectangularH3.LowDeficit.BAND.win0Row0R1818", "RectangularH3.LowDeficit.BAND.win0VWord1818", "RectangularH3.LowDeficit.BAND.win0VWords1818", "RectangularH3.LowDeficit.BAND.window0Column1818", "RectangularH3.LowDeficit.BAND.window0Column1818._proof_1", "RectangularH3.LowDeficit.BAND.window0NWord1818", "RectangularH3.LowDeficit.BAND.window0Owner1818", "RectangularH3.LowDeficit.BAND.window0Owner1818._proof_1", "RectangularH3.LowDeficit.BAND.window0Owner1818._proof_2", "RectangularH3.LowDeficit.BAND.window0VNat1818", "RectangularH3.LowDeficit.BAND.window0VNat_cast1818", "RectangularH3.LowDeficit.BAND.window0VPhysical1818", "RectangularH3.LowDeficit.BAND.window0WeightLit1818", "RectangularH3.LowDeficit.BAND.window0Weight_exact1818", "RectangularH3.LowDeficit.BAND.window0Weight_exact1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_firstRowA_cache1818", "RectangularH3.LowDeficit.BAND.window0_firstRowA_cache1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_firstVWord_physical1818", "RectangularH3.LowDeficit.BAND.window0_firstVWord_physical1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_row0_packed_product1818", "RectangularH3.LowDeficit.BAND.window0_row0_packed_product1818._proof_1_1", "_private.Band91Window0WeightedBlock1818.0.RectangularH3.LowDeficit.BAND.window0NWord_cast1818"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead1To61818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread1To6_1818", "RectangularH3.LowDeficit.BAND.window0_vread1To6_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread1To6_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead7To121818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread7To12_1818", "RectangularH3.LowDeficit.BAND.window0_vread7To12_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread7To12_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead13To181818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread13To18_1818", "RectangularH3.LowDeficit.BAND.window0_vread13To18_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread13To18_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead19To241818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread19To24_1818", "RectangularH3.LowDeficit.BAND.window0_vread19To24_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread19To24_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead25To301818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread25To30_1818", "RectangularH3.LowDeficit.BAND.window0_vread25To30_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread25To30_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0VRead31To341818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_vread31To34_1818", "RectangularH3.LowDeficit.BAND.window0_vread31To34_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_vread31To34_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0AllVRead1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_allVWords1818", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_10", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_11", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_12", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_13", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_14", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_15", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_16", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_17", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_18", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_2", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_3", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_4", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_5", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_6", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_7", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_8", "RectangularH3.LowDeficit.BAND.window0_allVWords1818._proof_1_9"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0AllCData1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.allWin0ACoeff1818", "RectangularH3.LowDeficit.BAND.allWin0CQuotient1818", "RectangularH3.LowDeficit.BAND.allWin0CResidue1818", "RectangularH3.LowDeficit.BAND.win0CLiteral1818", "RectangularH3.LowDeficit.BAND.win0CQWords1818", "RectangularH3.LowDeficit.BAND.win0CWords1818", "RectangularH3.LowDeficit.BAND.window0_allACoeffActual1818", "RectangularH3.LowDeficit.BAND.window0_allACoeffWords1818", "RectangularH3.LowDeficit.BAND.window0_allACoeffWords1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0CWords1To8_1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_CWords1To8_1818", "RectangularH3.LowDeficit.BAND.window0_CWords1To8_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_CWords1To8_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0CWords9To16_1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_CWords9To16_1818", "RectangularH3.LowDeficit.BAND.window0_CWords9To16_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_CWords9To16_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0CWords17To23_1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.window0_CWords17To23_1818", "RectangularH3.LowDeficit.BAND.window0_CWords17To23_1818._proof_1", "RectangularH3.LowDeficit.BAND.window0_CWords17To23_1818._proof_1_1"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0AllCPhysical1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.win0DonorMatrix1818", "RectangularH3.LowDeficit.BAND.window0_CWords0_reuse1818", "RectangularH3.LowDeficit.BAND.window0_CWords0_reuse1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_CWords0_reuse1818._proof_1_2", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_2", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_3", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_4", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_5", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_6", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_7", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_8", "RectangularH3.LowDeficit.BAND.window0_allCPacked1818._proof_1_9", "RectangularH3.LowDeficit.BAND.window0_allCPhysical1818", "RectangularH3.LowDeficit.BAND.window0_allCPhysical1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_allCPhysical1818._proof_1_2"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Window0ActualConstraint1818.olean"⟩
  let selected : List String := ["RectangularH3.LowDeficit.BAND.band91FlattenActive1818", "RectangularH3.LowDeficit.BAND.window0_column_of_product1818", "RectangularH3.LowDeficit.BAND.window0_column_of_product1818._proof_1_1", "RectangularH3.LowDeficit.BAND.window0_owner_of_product1818", "RectangularH3.LowDeficit.BAND.window0_owner_of_product1818._proof_1_1"]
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

#print axioms RectangularH3.LowDeficit.BAND.window0_owner_of_product1818._proof_1_1
