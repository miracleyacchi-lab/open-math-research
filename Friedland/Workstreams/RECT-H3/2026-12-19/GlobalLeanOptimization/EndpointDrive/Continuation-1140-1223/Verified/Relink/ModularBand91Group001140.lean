module
public import ModularRecentCuts1140
public import Mathlib.Tactic.NormNum.Prime
public meta import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayBand91001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-0013/Band91Integration/Singleton/Band91SingletonSupply0013.olean" ["RectangularH3.Backwards107.band91Hit0013", "RectangularH3.Backwards107.band91_singleton_grid_supply0013._proof_1_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/Band91Glue/Band91BlockSystemR41858.olean" ["RectangularH3.LowDeficit.BAND.Band91Coeff1858", "RectangularH3.LowDeficit.BAND.Band91CoeffSystem1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandEndpointInput.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput", "RectangularH3.LowDeficit.BAND.EndpointInput.a", "RectangularH3.LowDeficit.BAND.EndpointInput.b"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandRawCoordinates.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.L"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandEndpointInput.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.seed"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandRawCoordinates.olean" ["RectangularH3.LowDeficit.BAND.pmNext", "RectangularH3.LowDeficit.BAND.pmState.match_1", "RectangularH3.LowDeficit.BAND.pmState._f", "RectangularH3.LowDeficit.BAND.pmState", "RectangularH3.LowDeficit.BAND.EndpointInput.draw"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandEndpointInput.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.e"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandRawCoordinates.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.r", "RectangularH3.LowDeficit.BAND.EndpointInput.f"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandEndpointInput.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.lag"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandRawCoordinates.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.winStart"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandEndpointInput.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.c"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandRawCoordinates.olean" ["RectangularH3.LowDeficit.BAND.EndpointInput.winEnd", "RectangularH3.LowDeficit.BAND.EndpointInput.windowOffset", "RectangularH3.LowDeficit.BAND.EndpointInput.bandWeight", "RectangularH3.LowDeficit.BAND.EndpointInput.windowCount", "RectangularH3.LowDeficit.BAND.EndpointInput.coordZ", "RectangularH3.LowDeficit.BAND.EndpointInput.coordX", "RectangularH3.LowDeficit.BAND.EndpointInput.coordY"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91InitialArmPacked1818.olean" ["RectangularH3.LowDeficit.BAND.armRawNat1818._proof_1", "RectangularH3.LowDeficit.BAND.armRawNat1818._proof_3", "RectangularH3.LowDeficit.BAND.armRawNat1818._proof_2", "RectangularH3.LowDeficit.BAND.armRawNat1818._proof_4", "RectangularH3.LowDeficit.BAND.pairNWords1818", "RectangularH3.LowDeficit.BAND.pairNat1818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/objects/Band91LiteralFront1741.olean" ["RectangularH3.LowDeficit.BAND.raw91seed1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91InitialArmPacked1818.olean" ["RectangularH3.LowDeficit.BAND.armPhysical1818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91PhysicalSliceArms1818.olean" ["RectangularH3.LowDeficit.BAND.band91ArmMatrix1818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Lag0Support1818.olean" ["RectangularH3.LowDeficit.BAND.band91WinDonor1818._proof_1", "RectangularH3.LowDeficit.BAND.band91WinDonor1818._proof_2", "RectangularH3.LowDeficit.BAND.band91WinDonor1818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/Band91Glue/Band91BlockSystemR41858.olean" ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91BlockSystemR41858", "RectangularH3.LowDeficit.BAND.Band91CoeffSystem1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-scope-1858/Band91LastFreshStep1858.olean" ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91LastFreshStep1858", "RectangularH3.LowDeficit.BAND.band91LastFreshPost1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858NN"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91FreshPackedNormalizeR41858.olean" ["RectangularH3.LowDeficit.BAND.band91NormRead10_1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91Arm48NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm48NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm481818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm49/Band91Arm49NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast491858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm49NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm491818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm50/Band91Arm50NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast501858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm50NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm501818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/Band91Window22Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W22Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/BandW23Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW23Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm51/Band91Arm51NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast511858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm51NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm511818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/FastArms/Arm52/Band91Arm52NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast521858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm52NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm521818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W23Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W23Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W23Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2113/Windows/Band91Window23Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W23Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW24Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW24Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm53/Band91Arm53NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast531858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm53NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm531818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm54/Band91Arm54NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast541858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm54NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm541818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W24Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W24Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W24Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window24Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W24Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW25Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW25Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm55/Band91Arm55NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast551858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm55NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm551818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm56/Band91Arm56NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast561858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm56NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm561818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W25Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W25Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W25Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window25Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W25Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW26Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW26Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm57/Band91Arm57NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast571858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm57NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm571818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm58/Band91Arm58NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast581858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm58NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm581818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W26Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W26Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W26Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window26Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W26Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW27Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW27Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm59/Band91Arm59NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast591858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm59NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm591818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm60/Band91Arm60NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast601858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm60NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm601818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm61/Band91Arm61NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast611858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm61NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm611818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W27Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W27Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W27Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window27Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W27Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW28Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW28Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm62/Band91Arm62NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast621858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm62NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm621818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm63/Band91Arm63NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast631858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm63NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm631818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W28Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W28Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28VBase1858.olean" ["RectangularH3.LowDeficit.BAND.band91W28Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window28Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W28Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW29Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW29Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm64/Band91Arm64NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast641858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm64NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm641818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm65/Band91Arm65NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast651858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm65NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm651818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W29Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W29Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W29Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window29Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W29Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW30Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW30Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm66/Band91Arm66NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast661858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm66NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm661818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm67/Band91Arm67NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast671858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm67NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm671818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W30Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W30Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W30Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window30Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W30Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW31Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW31Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm68/Band91Arm68NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast681858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm68NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm681818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm69/Band91Arm69NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast691858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm69NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm691818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W31Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W31Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W31Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window31Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W31Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/BandW32Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW32Norm1858Kernel"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm70/Band91Arm70NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast701858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm70NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm701818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/FastArms/Arm71/Band91Arm71NativeKernel1818.olean" ["RectangularH3.LowDeficit.BAND.ArmFast711858NN", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm71NativeKernel1818", "RectangularH3.LowDeficit.BAND.nArm711818"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W32Fresh1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W32Post1858._proof_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32CActual1858.olean" ["RectangularH3.LowDeficit.BAND.band91W32Slot1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Window32Carry1858.olean" ["RectangularH3.LowDeficit.BAND.band91W32Post1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2159/Windows/Band91Block3Exit2159.olean" ["RectangularH3.LowDeficit.BAND.band91_block3_zero_2159._proof_1_1"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858BWords"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91SharedProduct1858.olean" ["RectangularH3.LowDeficit.BAND.bandRead26_1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858B"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858C", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Ix"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858RWords"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91SharedProduct1858.olean" ["RectangularH3.LowDeficit.BAND.bandRead10_1858"]
run_cmd x2ReplayBand91001140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858R"]
#print axioms RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91Arm71NativeKernel1818
