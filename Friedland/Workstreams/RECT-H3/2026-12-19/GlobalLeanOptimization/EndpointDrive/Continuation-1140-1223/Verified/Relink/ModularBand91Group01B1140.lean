module
public import ModularBand91Group01A1140
import all ModularBand91Group01A1140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false

meta def x2ReplayBand91Group01B1140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91ArmFast481858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858YRead", "_private.Band91ArmFast481858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast481858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast481858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast481858W", "RectangularH3.LowDeficit.BAND.ArmFast481858Word", "RectangularH3.LowDeficit.BAND.ArmFast481858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast481858AllPackedReads"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.arm48Index1818", "RectangularH3.LowDeficit.BAND.ArmFast481858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Free", "RectangularH3.LowDeficit.BAND.ArmFast481858QQ", "RectangularH3.LowDeficit.BAND.ArmFast481858RR", "RectangularH3.LowDeficit.BAND.ArmFast481858U"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91FreshPackedNormalizeR41858.olean" ["RectangularH3.LowDeficit.BAND.band91NormRead15_1858"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast481858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Piv", "RectangularH3.LowDeficit.BAND.ArmFast481858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Rel"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91InitialArmPacked1818.olean" ["RectangularH3.LowDeficit.BAND.armCoordXN_cast1818", "RectangularH3.LowDeficit.BAND.armCoordYN_cast1818", "RectangularH3.LowDeficit.BAND.armRawNat_cast1818"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91FreshPackedNormalizeR41858.olean" ["RectangularH3.LowDeficit.BAND.band91_fresh_normalized_rows1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_fresh_normalized_rows1858._proof_1_2", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91FreshPackedNormalizeR41858", "RectangularH3.LowDeficit.BAND.band91_fresh_normalized_rows1858", "RectangularH3.LowDeficit.BAND.band91NormalizeLeft1858", "RectangularH3.LowDeficit.BAND.band91NormalizePhysical1858", "RectangularH3.LowDeficit.BAND.band91_fresh_reconstruct_of_rows1858"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.arm48_kernel_reconstruct1818"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm49/Band91ArmFast491858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast491858R", "RectangularH3.LowDeficit.BAND.ArmFast491858Nat", "RectangularH3.LowDeficit.BAND.ArmFast491858Q", "RectangularH3.LowDeficit.BAND.ArmFast491858Quo", "RectangularH3.LowDeficit.BAND.ArmFast491858X", "RectangularH3.LowDeficit.BAND.ArmFast491858Y", "RectangularH3.LowDeficit.BAND.ArmFast491858Weight", "RectangularH3.LowDeficit.BAND.ArmFast491858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Packed", "RectangularH3.LowDeficit.BAND.ArmFast491858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858XRead", "RectangularH3.LowDeficit.BAND.ArmFast491858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858YRead", "_private.Band91ArmFast491858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast491858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast491858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast491858W", "RectangularH3.LowDeficit.BAND.ArmFast491858Word", "RectangularH3.LowDeficit.BAND.ArmFast491858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast491858AllPackedReads"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm49/Band91Arm49NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.arm49Index1818", "RectangularH3.LowDeficit.BAND.ArmFast491858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Free", "RectangularH3.LowDeficit.BAND.ArmFast491858QQ", "RectangularH3.LowDeficit.BAND.ArmFast491858RR", "RectangularH3.LowDeficit.BAND.ArmFast491858U", "RectangularH3.LowDeficit.BAND.ArmFast491858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast491858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Piv", "RectangularH3.LowDeficit.BAND.ArmFast491858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast491858Rel", "RectangularH3.LowDeficit.BAND.arm49_kernel_reconstruct1818"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm50/Band91ArmFast501858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast501858R", "RectangularH3.LowDeficit.BAND.ArmFast501858Nat", "RectangularH3.LowDeficit.BAND.ArmFast501858Q", "RectangularH3.LowDeficit.BAND.ArmFast501858Quo", "RectangularH3.LowDeficit.BAND.ArmFast501858X", "RectangularH3.LowDeficit.BAND.ArmFast501858Y", "RectangularH3.LowDeficit.BAND.ArmFast501858Weight", "RectangularH3.LowDeficit.BAND.ArmFast501858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Packed", "RectangularH3.LowDeficit.BAND.ArmFast501858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858XRead", "RectangularH3.LowDeficit.BAND.ArmFast501858YRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858YRead", "_private.Band91ArmFast501858Physical.0.RectangularH3.LowDeficit.BAND.ArmFast501858WeightRead", "RectangularH3.LowDeficit.BAND.ArmFast501858RawExact", "RectangularH3.LowDeficit.BAND.ArmFast501858W", "RectangularH3.LowDeficit.BAND.ArmFast501858Word", "RectangularH3.LowDeficit.BAND.ArmFast501858ReadWord._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858ReadWord", "RectangularH3.LowDeficit.BAND.ArmFast501858AllPackedReads"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm50/Band91Arm50NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.arm50Index1818", "RectangularH3.LowDeficit.BAND.ArmFast501858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Free", "RectangularH3.LowDeficit.BAND.ArmFast501858QQ", "RectangularH3.LowDeficit.BAND.ArmFast501858RR", "RectangularH3.LowDeficit.BAND.ArmFast501858U", "RectangularH3.LowDeficit.BAND.ArmFast501858NormPack._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858NormPack", "RectangularH3.LowDeficit.BAND.ArmFast501858Piv._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Piv", "RectangularH3.LowDeficit.BAND.ArmFast501858Rel._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast501858Rel", "RectangularH3.LowDeficit.BAND.arm50_kernel_reconstruct1818"]
run_cmd x2ReplayBand91Group01B1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91ContiguousSupport1858.olean" ["RectangularH3.LowDeficit.BAND.band91FreshLabel1858._proof_1"]
#print axioms RectangularH3.LowDeficit.BAND.arm50_kernel_reconstruct1818
