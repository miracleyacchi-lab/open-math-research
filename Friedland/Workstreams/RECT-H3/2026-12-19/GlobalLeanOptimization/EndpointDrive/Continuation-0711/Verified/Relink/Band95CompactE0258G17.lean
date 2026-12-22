import Band95CompactE0258G17Part01
open Lean Elab Command
set_option Elab.async false

run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/BandRows98To1001703.olean"⟩
  let selected : List String := ["RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows._proof_1_1", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows._proof_1_2", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows._proof_1_3", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows._proof_1_5", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.liftRow._proof_1", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows._proof_1_4", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.liftRow._proof_2", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.liftRow", "_private.BandRows98To1001703.0.RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.sameLeft._proof_1_1", "_private.BandRows98To1001703.0.RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.sameLeftFirst._proof_1_1", "_private.BandRows98To1001703.0.RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.sameLeft", "_private.BandRows98To1001703.0.RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.sameLeftFirst", "RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.all_rows"]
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


#print axioms RectangularH3.BandCoordinate.Mixed1522.Rows98v1703.liftRow
