import Band95CompactE0258G01Part01
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandFolded106To108Mark6To121703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.N106T6.Idx", "RectangularH3.BandCoordinate.Mixed1522.N106T6.aCast", "RectangularH3.BandCoordinate.Mixed1522.N106T6.aNat", "RectangularH3.BandCoordinate.Mixed1522.N106T6.coordinate", "RectangularH3.BandCoordinate.Mixed1522.N106T6.folded_matches_target1522", "RectangularH3.BandCoordinate.Mixed1522.N106T6.folded_matches_target1522._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N106T6.folded_matches_target1522._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N106T6.leftRow", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_10", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_11", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_12", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_6", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_7", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_8", "RectangularH3.BandCoordinate.Mixed1522.N106T6.packedD0._proof_1_9", "RectangularH3.BandCoordinate.Mixed1522.N106T6.qTape", "RectangularH3.BandCoordinate.Mixed1522.N106T6.quotient", "RectangularH3.BandCoordinate.Mixed1522.N106T6.target", "RectangularH3.BandCoordinate.Mixed1522.N106T6.uTape", "RectangularH3.BandCoordinate.Mixed1522.N106T6.vCast", "RectangularH3.BandCoordinate.Mixed1522.N106T6.vCast._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.N106T6.vTape", "RectangularH3.BandCoordinate.Mixed1522.N106T6.vWeight", "RectangularH3.BandCoordinate.Mixed1522.N106T6.β"]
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



#print axioms RectangularH3.BandCoordinate.Mixed1522.N106T6.β
