import D2ExactP320005
import Lean.AddDecl
import Lean.Elab.Command
import Lean.Util.FoldConsts
import OfficialAdaptiveBalancedQuota2258
import OfficialAdaptiveRemainder2258
import OfficialBalancedQuotas2232
import OfficialD2FirstPressure0005
import OfficialD2SecondPressure0005
import OfficialMixedThree2342
import OfficialOddPencil2320
import OfficialSmallSecond2320

open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/P34LiveAndExactD20027.olean"⟩
  let selected : List String := ["RectangularH3.Backwards107.D2P33Candidates0027", "RectangularH3.Backwards107.D2P34Candidates0027", "RectangularH3.Backwards107.band_live_p34_0027._proof_1_1", "RectangularH3.Backwards107.g29_live_p34_0027._proof_1_1", "RectangularH3.Backwards107.p33_second_exact_three_0027", "RectangularH3.Backwards107.p34_second_exact_two_0027"]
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


#print axioms RectangularH3.Backwards107.p34_second_exact_two_0027
