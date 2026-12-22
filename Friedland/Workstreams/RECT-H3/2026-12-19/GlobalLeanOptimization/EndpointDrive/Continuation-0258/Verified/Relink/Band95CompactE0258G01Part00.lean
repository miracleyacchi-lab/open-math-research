import Band95CompactE0258G00
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandCoordinateRoster1458.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate1458.e", "RectangularH3.BandCoordinate1458.labelEquiv", "RectangularH3.BandCoordinate1458.rawX", "RectangularH3.BandCoordinate1458.rawX.match_1", "RectangularH3.BandCoordinate1458.rawY", "RectangularH3.BandCoordinate1458.raw_coordinate_zeros1458", "RectangularH3.BandCoordinate1458.raw_pair_restriction1458", "RectangularH3.BandCoordinate1458.retained_cell1458", "RectangularH3.BandCoordinate1458.retained_cell1458._proof_1_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.bwd", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.bwd._proof_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.fTag", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.fTag._proof_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.fwd", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.fwd._proof_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.gTag", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.gTag._proof_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.ipt", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.itags", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.left", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.left._proof_1_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.leftTag", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.leftTag._proof_1_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.pts", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.right", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.right._proof_1_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.rightTag", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.rightTag._proof_1_1", "_private.BandCoordinateRoster1458.0.RectangularH3.BandCoordinate1458.tags"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandPilotGaleGlue1422.olean"⟩
  let selected : List String := ["RectangularH3.BandPilotGale.Big", "RectangularH3.BandPilotGale.D", "RectangularH3.BandPilotGale.I", "RectangularH3.BandPilotGale.O", "RectangularH3.BandPilotGale.Small", "RectangularH3.BandPilotGale.T", "RectangularH3.BandPilotGale.coeff", "RectangularH3.BandPilotGale.coeff.match_1", "RectangularH3.BandPilotGale.coeff11", "RectangularH3.BandPilotGale.coeff12", "RectangularH3.BandPilotGale.coeff_donor", "RectangularH3.BandPilotGale.d", "RectangularH3.BandPilotGale.grid_13_13_95_of_one_gale_witness1422", "RectangularH3.BandPilotGale.grid_13_13_95_of_one_gale_witness1422._proof_1_1", "RectangularH3.BandPilotGale.grid_13_13_95_of_one_gale_witness1422._proof_1_2", "RectangularH3.BandPilotGale.keep", "RectangularH3.BandPilotGale.keep._proof_1", "RectangularH3.BandPilotGale.keep._proof_2", "RectangularH3.BandPilotGale.nested_gale_1353", "RectangularH3.BandPilotGale.o", "_private.BandPilotGaleGlue1422.0.RectangularH3.BandPilotGale.a", "_private.BandPilotGaleGlue1422.0.RectangularH3.BandPilotGale.change_marks"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/D8GaleFiniteInjective1353.olean"⟩
  let selected : List String := ["RectangularH3.Gale.actual_gale_of_mod_injective1353"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandPilotGaleMod1422.olean"⟩
  let selected : List String := ["RectangularH3.BandPilotGale.lInt", "_private.BandPilotGaleMod1422.0.RectangularH3.BandPilotGale.ltab"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandMixedData1522.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Dt", "RectangularH3.BandCoordinate.Mixed1522.Et", "RectangularH3.BandCoordinate.Mixed1522.Gt", "RectangularH3.BandCoordinate.Mixed1522.H", "RectangularH3.BandCoordinate.Mixed1522.Hnat", "RectangularH3.BandCoordinate.Mixed1522.Hnat_bound", "RectangularH3.BandCoordinate.Mixed1522.L", "RectangularH3.BandCoordinate.Mixed1522.Ot", "RectangularH3.BandCoordinate.Mixed1522.Qt", "RectangularH3.BandCoordinate.Mixed1522.eta", "RectangularH3.BandCoordinate.Mixed1522.hL", "RectangularH3.BandCoordinate.Mixed1522.hL._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.hPi", "RectangularH3.BandCoordinate.Mixed1522.hPi._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.pi", "RectangularH3.BandCoordinate.Mixed1522.pi._proof_1", "RectangularH3.BandCoordinate.Mixed1522.readWord", "_private.BandMixedData1522.0.RectangularH3.BandCoordinate.Mixed1522.hTape", "_private.BandMixedData1522.0.RectangularH3.BandCoordinate.Mixed1522.pTape", "_private.BandMixedData1522.0.RectangularH3.BandCoordinate.Mixed1522.rTape"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/GaleDonorElimination1522.olean"⟩
  let selected : List String := ["RectangularH3.Gale.donorReduced1522", "RectangularH3.Gale.donorReduced1522.match_1", "RectangularH3.Gale.galeReduced_inj_of_donorReduced1522", "RectangularH3.Gale.galeReduced_inj_of_donorReduced1522.match_1_3", "RectangularH3.Gale.galeReduced_inj_of_donorReduced1522.match_1_5"]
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
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandCanonicalU1624.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.U1624", "RectangularH3.BandCoordinate.Mixed1522.canonU1624", "RectangularH3.BandCoordinate.Mixed1522.flatU1624", "RectangularH3.BandCoordinate.Mixed1522.flatU1624._proof_1", "RectangularH3.BandCoordinate.Mixed1522.flatU1624._proof_2", "RectangularH3.BandCoordinate.Mixed1522.inverseWords1624", "RectangularH3.BandCoordinate.Mixed1522.rowChecked1624"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.rowChecked1624
