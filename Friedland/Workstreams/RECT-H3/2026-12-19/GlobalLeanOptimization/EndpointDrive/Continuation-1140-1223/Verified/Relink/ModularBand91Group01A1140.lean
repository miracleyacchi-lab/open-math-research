module
public import ModularBand91Group001140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false

meta def x2ReplayBand91Group01A1140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858Free._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Free", "RectangularH3.LowDeficit.BAND.BandW22Norm1858FreeRows._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858FreeRows"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858AWords", "RectangularH3.LowDeficit.BAND.BandW22Norm1858A"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858Data.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858L", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Pivot._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Pivot"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858.olean" ["RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_bandW22Kernel1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandExactNullspaceRows.olean" ["RectangularH3.LowDeficit.BAND.exact_of_free_and_pivot"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BandNormalizedKernelBridge1200.olean" ["RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_rows1200", "RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200._simp_1_1", "RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/G29PackedDigits.olean" ["RectangularH3.Packet.G29Packed.pack.match_1", "RectangularH3.Packet.G29Packed.pack._f", "RectangularH3.Packet.G29Packed.pack"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858BWordRead._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858BWordRead", "RectangularH3.LowDeficit.BAND.BandW22Norm1858QWords"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91SharedProduct1858.olean" ["RectangularH3.LowDeficit.BAND.bandRead16_1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858Q", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.BandW22Norm1858Packed"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91SharedProduct1858.olean" ["RectangularH3.LowDeficit.BAND.band91_shared_product1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_shared_product1858._proof_1_2"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/G29PackedDigits.olean" ["RectangularH3.Packet.G29Packed.eq_of_pack_eq", "RectangularH3.Packet.G29Packed.pack_cons", "RectangularH3.Packet.G29Packed.pack_zip_affine", "RectangularH3.Packet.G29Packed.map_mod_of_pack_affine", "RectangularH3.Packet.G29Packed.pack_map_mul"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/G29PackedProductRow.olean" ["RectangularH3.Packet.G29Packed.pack_ofFn_sum", "RectangularH3.Packet.G29Packed.pack_ofFn_weighted_sum", "_private.G29PackedProductRow.0.RectangularH3.Packet.G29Packed.zipWith_ofFn_same", "RectangularH3.Packet.G29Packed.zmod_product_row_of_exact_pack"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PackedMatMul1312.olean" ["RectangularH3.Packet.G29Packed.zmod_matmul_of_exact_packed_rows1312"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91SharedProduct1858.olean" ["RectangularH3.LowDeficit.BAND.band91_shared_product1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Norm1858Fast1858.olean" ["RectangularH3.LowDeficit.BAND.BandW22Norm1858Exact"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/Windows/BandW22Kernel1858.olean" ["_private.BandW22Kernel1858.0.RectangularH3.LowDeficit.BAND.BandW22Norm1858MatrixMul", "RectangularH3.LowDeficit.BAND.BandW22Kernel1858Reconstruct"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91Arm0NormData1818.olean" ["RectangularH3.LowDeficit.BAND.arm0Index1818"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91ArmFast481858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858R", "RectangularH3.LowDeficit.BAND.ArmFast481858Nat", "RectangularH3.LowDeficit.BAND.ArmFast481858Q", "RectangularH3.LowDeficit.BAND.ArmFast481858Quo", "RectangularH3.LowDeficit.BAND.ArmFast481858X", "RectangularH3.LowDeficit.BAND.ArmFast481858Y", "RectangularH3.LowDeficit.BAND.ArmFast481858Weight"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91ArmFastReaderR21858.olean" ["RectangularH3.LowDeficit.BAND.bandArmPair1858._proof_1", "RectangularH3.LowDeficit.BAND.bandArmPair1858._proof_3", "RectangularH3.LowDeficit.BAND.bandArmPair1858._proof_2", "RectangularH3.LowDeficit.BAND.bandArmPair1858._proof_4"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideData1858.olean" ["RectangularH3.LowDeficit.BAND.pairWideWords1858", "RectangularH3.LowDeficit.BAND.pairWideWord1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91ArmFastReaderR21858.olean" ["RectangularH3.LowDeficit.BAND.bandArmPairWord1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91InitialArmPacked1818.olean" ["RectangularH3.LowDeficit.BAND.betaArm1818"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91ArmFast481858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858Packed._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858Packed"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-scope-1818/Band91Packed/Band91InitialArmPacked1818.olean" ["RectangularH3.LowDeficit.BAND.armCoordXN1818", "RectangularH3.LowDeficit.BAND.armCoordYN1818", "RectangularH3.LowDeficit.BAND.armRawNat1818"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91ArmFastReaderR21858.olean" ["RectangularH3.LowDeficit.BAND.bandArmPair1858", "RectangularH3.LowDeficit.BAND.bandArmWeight1858", "RectangularH3.LowDeficit.BAND.armRawNat_sum1858", "RectangularH3.LowDeficit.BAND.band91_arm_raw_read_of_packed1858._proof_1_1", "RectangularH3.LowDeficit.BAND.band91_arm_raw_read_of_packed1858._proof_1_2"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead01858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead01858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead01858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead101858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead101858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead101858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead111858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead111858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead111858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead11858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead11858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead11858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead121858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead121858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead121858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead21858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead21858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead21858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead31858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead31858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead31858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead41858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead41858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead41858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead51858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead51858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead51858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead61858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead61858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead61858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead71858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead71858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead71858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead81858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead81858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead81858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead91858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead91858._proof_1_1", "RectangularH3.LowDeficit.BAND.pairWideRead91858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91PairWideRead1858.olean" ["RectangularH3.LowDeficit.BAND.pairWideRead1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-root-1858/FastArms/Band91ArmFastReaderR21858.olean" ["RectangularH3.LowDeficit.BAND.bandArmPairWord_read1858", "RectangularH3.LowDeficit.BAND.bandArmPair_lt1858", "RectangularH3.LowDeficit.BAND.bandArmWeight_lt1858", "RectangularH3.LowDeficit.BAND.instFactPrimeOfNatNat_band91ArmFastReaderR21858", "RectangularH3.LowDeficit.BAND.band91_arm_raw_read_of_packed1858"]
run_cmd x2ReplayBand91Group01A1140 "/workspace/scratch/2ad3bf610b58/h3-link-2033/FastArms/Arm48/Band91ArmFast481858Physical.olean" ["RectangularH3.LowDeficit.BAND.ArmFast481858XRead._proof_1_1", "RectangularH3.LowDeficit.BAND.ArmFast481858XRead"]
#print axioms RectangularH3.LowDeficit.BAND.ArmFast481858XRead
