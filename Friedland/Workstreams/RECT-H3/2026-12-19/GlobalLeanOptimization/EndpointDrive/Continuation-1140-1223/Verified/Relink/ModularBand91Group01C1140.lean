module
public import ModularBand91Group01B1140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false

meta def x2ReplayBand91Group01C1140 (path : String) (selected : List String) : CommandElabM Unit := do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨path⟩
  for name in selected do
    let some c := d.constants.find? (fun t => t.name.toString == name)
      | throwError "original declaration absent: {name}"
    if (← getEnv).contains c.name then
      throwError "unexpected previously imported declaration: {name}"
    match c with
    | .inductInfo info =>
      unless info.all == [info.name] && info.numNested == 0 && !info.isUnsafe do
        throwError "unsupported inductive form: {name}"
      let ctors ← info.ctors.mapM (fun n => do
        let some (.ctorInfo v) := d.constants.find? (·.name == n)
          | throwError "original constructor absent: {n}"
        pure ({name := v.name, type := v.type} : Constructor))
      liftCoreM <| Lean.addDecl (.inductDecl info.levelParams info.numParams [{name := info.name, type := info.type, ctors := ctors}] false)
      let some (.inductInfo k) := (← getEnv).find? info.name
        | throwError "kernel failed to register inductive: {name}"
      unless info.name == k.name && info.levelParams == k.levelParams && info.type == k.type && info.numParams == k.numParams && info.numIndices == k.numIndices && info.all == k.all && info.ctors == k.ctors && info.numNested == k.numNested && info.isRec == k.isRec && info.isUnsafe == k.isUnsafe && info.isReflexive == k.isReflexive do
        throwError "different checked inductive metadata: {name}"
      for n in info.ctors do
        let some (.ctorInfo orig) := d.constants.find? (·.name == n)
          | throwError "missing original constructor"
        let some (.ctorInfo checked) := (← getEnv).find? n
          | throwError "missing checked constructor"
        unless orig == checked do throwError "different constructor metadata: {n}"
      for v in d.constants do
        match v with
        | .recInfo orig =>
          if orig.all.contains info.name then
            let some (.recInfo checked) := (← getEnv).find? orig.name
              | throwError "missing checked recursor: {orig.name}"
            unless orig == checked do throwError "different recursor metadata: {orig.name}"
        | _ => pure ()
    | _ =>
      let env ← getEnv
      unless c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) do
        throwError "missing exact dependency: {name}: {c.getUsedConstantsAsSet.toList.filter (fun n => !env.contains n)}"
      let dec : Declaration ← match c with
        | .thmInfo info => pure (.thmDecl info)
        | .defnInfo info =>
          if info.safety == .safe then pure (.defnDecl info)
          else throwError "non-safe definition: {name}"
        | .opaqueInfo info =>
          if !info.isUnsafe then pure (.opaqueDecl info)
          else throwError "non-safe opaque: {name}"
        | _ => throwError "unsupported declaration; no axioms: {name}"
      liftCoreM <| Lean.addDecl dec (forceExpose := match c with | .defnInfo _ => true | _ => false)
      let some checked := (← getEnv).find? c.name
        | throwError "kernel did not register declaration: {name}"
      unless checked.type == c.type && checked.levelParams == c.levelParams &&
          checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
        throwError "kernel declaration differs: {name}"
      match c, checked with
      | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
      | .defnInfo v, .defnInfo w =>
        unless v.hints == w.hints && v.safety == w.safety do
          throwError "kernel reducibility/safety differs: {name}"
      | _, _ => throwError "kernel kind differs: {name}"
  let _ := reg

run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91ContiguousSupport1858.olean" ["RectangularH3.LowDeficit.BAND.band91FreshLabel1858._proof_2", "RectangularH3.LowDeficit.BAND.band91FreshLabel1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91SingleOldStep1858.olean" ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91SingleOldStep1858", "RectangularH3.LowDeficit.BAND.band91V1858", "RectangularH3.LowDeficit.BAND.band91V_mulVec1858._simp_1_3"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/objects/BandOneSidedCarry1818.olean" ["RectangularH3.LowDeficit.BAND.bandJoin1818"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91SingleOldStep1858.olean" ["RectangularH3.LowDeficit.BAND.band91V_mulVec1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Physical1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Physical1858AWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858A", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858B", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Physical1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW22Physical1858QWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Q", "RectangularH3.LowDeficit.BAND.BandW22Physical1858RWords", "RectangularH3.LowDeficit.BAND.BandW22Physical1858R", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Packed", "RectangularH3.LowDeficit.BAND.BandW22Physical1858Exact"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22CLiterals1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22CLiterals1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22OldReader1858", "RectangularH3.LowDeficit.BAND.band91W22OldWeight1858", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_2", "RectangularH3.LowDeficit.BAND.band91W22Weight1858._proof_3", "RectangularH3.LowDeficit.BAND.band91W22Weight1858", "RectangularH3.LowDeficit.BAND.band91W22V1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_5", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_6", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_7", "RectangularH3.LowDeficit.BAND.band91W22VExact1858._proof_1_8"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows01858.olean" ["RectangularH3.LowDeficit.BAND.band91W22VRows01858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows01858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows01858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows121858.olean" ["RectangularH3.LowDeficit.BAND.band91W22VRows121858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows121858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows121858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VRows241858.olean" ["RectangularH3.LowDeficit.BAND.band91W22VRows241858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22VRows241858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22VRows241858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22VExact1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Donor1858FastRead.olean" ["RectangularH3.LowDeficit.BAND.bandW22Donor1858FastLabel._proof_1", "RectangularH3.LowDeficit.BAND.bandW22Donor1858FastLabel"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm113/Band91ArmFast1131858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast1131858R", "RectangularH3.LowDeficit.BAND.ArmFast1131858Nat", "RectangularH3.LowDeficit.BAND.ArmFast1131858Q", "RectangularH3.LowDeficit.BAND.ArmFast1131858Quo", "RectangularH3.LowDeficit.BAND.ArmFast1131858X", "RectangularH3.LowDeficit.BAND.ArmFast1131858Y", "RectangularH3.LowDeficit.BAND.ArmFast1131858Weight", "RectangularH3.LowDeficit.BAND.ArmFast1131858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858Packed", "RectangularH3.LowDeficit.BAND.ArmFast1131858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858XRead", "RectangularH3.LowDeficit.BAND.ArmFast1131858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast1131858YRead", "_private.Band91ArmFast1131858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast1131858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast1131858RawExact", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFast1131858Physical", "RectangularH3.LowDeficit.BAND.ArmFast1131858PhysicalExact"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Donor1858FastRead.olean" ["RectangularH3.LowDeficit.BAND.bandW22Donor1858FastRead"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22CPhysical1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22OldWeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22OldWeightRead1858", "RectangularH3.LowDeficit.BAND.band91W22Pick1858._proof_1", "RectangularH3.LowDeficit.BAND.band91W22Pick1858", "RectangularH3.LowDeficit.BAND.band91W22Support1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22Support1858", "RectangularH3.LowDeficit.BAND.band91W22WeightRead1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91W22WeightRead1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91ContiguousSupport1858.olean" ["RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858._proof_1_4", "RectangularH3.LowDeficit.BAND.band91_contiguous_support_sum1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/objects/BandOneSidedCarry1818.olean" ["RectangularH3.LowDeficit.BAND.bandCarry1818"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91LastFreshStep1858.olean" ["RectangularH3.LowDeficit.BAND.band91_last_fresh_step1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_2", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_3", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858._proof_1_4", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Window22Carry1858", "RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858BWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858B"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858C", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Ix"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858RWords", "RectangularH3.LowDeficit.BAND.BandW23Norm1858R"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW23Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW23Norm1858FreeRows"]
run_cmd x2ReplayBand91Group01C1140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858AWords"]
#print axioms RectangularH3.LowDeficit.BAND.BandW23Norm1858AWords
