#!/usr/bin/env bash
# R10: v132 only two missing local Decidable instance scopes and previously skipped ledger; plus independent two tiny pure native intersection algebra. 57 exact previous raw load-only. No 440/geometry/old pure reproof.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-r10-cover-ledger-two-and-independent-bc-pure-intersection'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-current-narrow-phase.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic_Ring lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
emit_verified_return() {
  local a="$1" n="$2" bytes sha p ps pn pc
  bytes=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1)
  if (( bytes<=1048576 ));then
    printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$bytes" "$sha"
    base64 -w 3000 "$a" | sed 's/^/H3_ARTIFACT_CHUNK /'
    printf '\nH3_ARTIFACT_END %s\n' "$sha"
  else
    # Numbered pieces (600,000 bytes or less), ordered and aggregate checked.
    split -b 600000 -d -a 3 "$a" "$a.part"
    local -a parts=("$a".part[0-9][0-9][0-9])
    pc=${#parts[@]}
    [[ "$pc" -ge 2 ]]
    [[ "$(cat "${parts[@]}" | sha256sum | cut -d' ' -f1)" == "$sha" ]]
    printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$n" "$bytes" "$sha" "$pc"
    for p in "${parts[@]}"; do
      ps=$(sha256sum "$p"|cut -d' ' -f1);pn=$(wc -c < "$p")
      (( pn<=600000 && pn>0 ))
      printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$p")" "$pn" "$ps"
      base64 -w 3000 "$p" | sed 's/^/H3_ARTIFACT_CHUNK /'
      printf '\nH3_ARTIFACT_END %s\n' "$ps"
    done
    printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$n" "$sha" "$pc"
  fi
}

cat > exact-flex-core-parent-and-donor-pins.json <<'PINS_EOF'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "members": 17,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=12; kernel=independent;",
    "raw": {
      "FBFCExactNativeCyclicFlowMinPrefixDec28R2.olean": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e"
    },
    "source": {}
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "members": 20,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=7; kernel=independent;",
    "raw": {
      "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.olean": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326"
    },
    "source": {}
  },
  {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "file": "161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_original_core_numerical_iff=accepted;",
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f",
      "FBFCNativeOriginalCoreNumericalEquivalenceDec28.olean": "fb91bd53262170c0e33799b602c89eae129bc90d5aef0dcdcdf326799c9d0cbc"
    },
    "source": {}
  },
  {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "file": "161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_width_free_original_canonical_same_all_owner_packets=accepted;",
    "raw": {
      "complete-2601-proof-facets-pins.tsv": "29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c",
      "FBFCSelectedOriginalNativePacketProofsDec28.olean": "ccaa9f39e5a81515ba6a6bc44c6bc28475c03c5c937f537ff8e376a190d377e5",
      "U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28.olean": "7eef653811262484f847ae5d26cd225f97f4f1cac0ab2e90d49f4abbf7fda2be"
    },
    "source": {}
  },
  {
    "commit": "3acb1cf9b84c00711bb64a8900e8ca3342fdef87",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "0d8772bfac75da443d877c0d2c1e16b15bdc6a1f7b4cc3693fa7c95dfe4ddc1a",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalDec28R4.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalDec28R4.acceptance.log",
    "marker": "FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalDec28R4.olean": "7cfa29b530ba759ce94e2acb6e1645af956586b70a52c7d0ede839266a146730"
    }
  },
  {
    "commit": "f6cb5d5f172364eb619f4b781583eae2aefcc91e",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-One-State-Linear-Checker-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "722701941d8fcb10c752e52e4263acef15c2c010d088b85665e9d0b6f47bc731",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.acceptance.log",
    "marker": "FBFC_FLEX_SINGLE_STATE_LINEAR_CHECKER_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.olean": "5ee09f4256f599897d7c22fdc41290819336ba13c20d0174dfb1082edd4df420"
    }
  },
  {
    "commit": "7db20065ab51e36e8a5797e48a93a0d9b954c41d",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-Signed-Cycle-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "8beb2a0c901001424bdc843e6ec9ad17a94246147c0d3339b77cbed9e5d87331",
    "members": 20,
    "sums": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.SHA256SUMS",
    "accept": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_SIGNED_CYCLE=accepted;",
    "raw": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.olean": "c082ffd4d167ea9862904df22c1d94f815ab9441001db112475e487938e44ad6"
    },
    "source": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.lean": "39b309d5ba2fda4cd51db74b8ebe671a7f5c2703074394ccd4929c881ade2b78"
    }
  },
  {
    "commit": "e55e0e3f27e8fe39f7faa1e2df77e8b5aac92bb5",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-One-Pass-Bool-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "b254c423a364c5e036e3f691d683038aecd12b5c2844611f2870e2918c01290e",
    "members": 20,
    "sums": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.SHA256SUMS",
    "accept": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_ONE_PASS_BOOL=accepted;",
    "raw": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.olean": "1ed1b9720a354c32608b4bb0027c023070446d762f974abc2f737908c5361ef3"
    },
    "source": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.lean": "0a3935aff3848eede6417c5cd5efdf0b5d2d416029643a9017c06575f8fd9bb3"
    }
  },
  {
    "commit": "aaf3642966f7d50860bac0ad0e7c3886d2b6ffbc",
    "file": "161728668778-H3-FBFC-Actual-Original-Flex40-Complete-Same-Owner-Variable-Interval-Logical-Bool-Iff-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "81adc69afc533a22c75382767bc5ba92df82aa1e4b3f3360727170f51eda56f9",
    "members": 20,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "ACTUAL_FLEX40_ORIGINAL_CORE_AND_RESERVE_EQUIVALENT_TO_COMPLETE_LOGICAL_BOOL=accepted;",
    "raw": {
      "FBFCActualExternalFlex40CoreReserveCapSelectedDec28.olean": "dc6a7bdffeba9ea69f37b76e4ef584bdbf2491b6e90ba3e534b101108764afb0",
      "ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5.olean": "81a0f52c0d1fc28fe42a1036f8bcffe15dd8da720f92f421ebcac7ddacf219a1"
    }
  },
  {
    "commit": "1242ec3c4ae935e90d491cfe355c156a76a2776b",
    "file": "161728668891-H3-FBFC-Original-Signed-Cycle-Integral-Affine-Endpoint-All-Intermediate-Owners-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "00af8607d5fc233572e8578379ddd828dff5487b715386dd2f6a908a2301222a",
    "members": 17,
    "sums": "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.SHA256SUMS",
    "accept": "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.acceptance.log",
    "marker": "FBFC_FLEX_INTEGRAL_AFFINE_PHASE_ENDPOINT_TO_ALL_INTERMEDIATE_OWNER_CYCLES=accepted;",
    "raw": {
      "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.olean": "784d577878300c3f7ba61a9a896be5014b84ee3d0e428cc472c85be4fec74f37"
    }
  },
  {
    "commit": "5a1028ab1c564e8f4888e4bac1444ab39aae6055",
    "file": "161696540940-H3-FBFC-Exact-Sharp-Adjacent-Degree-Floor-Ceil-Independent-Pure-Strict-Type-Independent-K-Dec28R3.tar.xz.b64.txt",
    "sha": "ba7d7a49938f1ef7c9241526a76c26a2c71226d916306043a0a70541c105d8a1",
    "members": 15,
    "sums": "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.SHA256SUMS",
    "accept": "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.acceptance.log",
    "marker": "accepted;",
    "raw": {
      "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.olean": "2029e79f8e9171c79a29ef7eb0f91b1e2341dc30ad8a3088d9e4c8e73e6ad31a"
    },
    "source": {}
  },
  {
    "commit": "ff6d6b608783b5db4de251acb420530c3c0ef951",
    "file": "161778140479-H3-FBFC-Current-Phase-H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "ea0a599eaab2dd03e224e2f731b3a3c83f0f9082fd3509f8d109d3c6c6a50a57",
    "members": 18,
    "sums": "H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.SHA256SUMS",
    "accept": "H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2;",
    "raw": {
      "H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.olean": "13005c503d280191d651702de85fa2fed53f29dd6772d34ce89b89a214c93cc0"
    },
    "source": {
      "H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.lean": "0da5a442636f6742610c3ec6d7ec350bf0efe5439bcfcf1ebb13868ab60c55a8"
    }
  },
  {
    "commit": "690b84b1d65ed0467c79c542deb3d46ed4159d74",
    "file": "161778140479-H3-FBFC-Current-Phase-H3OriginalRankTopPhaseAffineNumericWindowDec28R5-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "af4d89e4e32b8107bedf2995228735a9490a69180942c613c8a2605615b38a63",
    "members": 18,
    "sums": "H3OriginalRankTopPhaseAffineNumericWindowDec28R5.SHA256SUMS",
    "accept": "H3OriginalRankTopPhaseAffineNumericWindowDec28R5.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3OriginalRankTopPhaseAffineNumericWindowDec28R5;",
    "raw": {
      "H3OriginalRankTopPhaseAffineNumericWindowDec28R5.olean": "30c5cf4cf21969954f4ca31a2da3479a4a13ccf6541120d60c0fe03ac09efbd4"
    },
    "source": {
      "H3OriginalRankTopPhaseAffineNumericWindowDec28R5.lean": "25e2e2dea17d2c490e1ed0867c8c9eee8f6da478e0ccf7e0aef38b90969eaf2d"
    }
  },
  {
    "commit": "218c3078e54fd9f474a39d09e58ffaf8d324dafc",
    "file": "161804636325-H3-FBFC-Current-Phase-H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "72db525925b53419b5c04a247a17c84bd6d07d1e41d392209c34dad5d83a3b1c",
    "members": 18,
    "sums": "H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.SHA256SUMS",
    "accept": "H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28;",
    "raw": {
      "H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.olean": "993a229e512162313bdb0155092d70036a866ac3f324661b0f57719274203c3f"
    },
    "source": {
      "H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.lean": "d9cc4a06afd58e23c6d1499b8d129ae8adb7b94816627dfbd85424d840b4e779"
    }
  },
  {
    "commit": "53f62aa06c6916a18cbe3c04bc2e0f4e012fc701",
    "file": "161804636325-H3-FBFC-Current-Phase-H3ExactIntegerAffineWindowSolverDec28R2-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "4c507ef6169057a84f3c50ba039c8edad0aa194c6390647c4ec085772a31fb86",
    "members": 18,
    "sums": "H3ExactIntegerAffineWindowSolverDec28R2.SHA256SUMS",
    "accept": "H3ExactIntegerAffineWindowSolverDec28R2.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3ExactIntegerAffineWindowSolverDec28R2;",
    "raw": {
      "H3ExactIntegerAffineWindowSolverDec28R2.olean": "532c20be5428354eeef94177fd2b136bb5f22d666cae5bafa15643756d66b209"
    },
    "source": {
      "H3ExactIntegerAffineWindowSolverDec28R2.lean": "59d9f1d5814d1e15e6f5a7ed402ce63f313a0bdc7efeed2a1ed1a52ec5298343"
    }
  },
  {
    "commit": "f9313c2cdbf152751cbaadd53a769128fa0ba79e",
    "file": "161812517283-H3-FBFC-Current-Phase-ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "f20809483efdf29e623019f8e96cbb44cd7380124de339306fa7ab095a10e631",
    "members": 18,
    "sums": "ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.SHA256SUMS",
    "accept": "ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28;",
    "raw": {
      "ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.olean": "a9dd9bb60b9087843e8159709694897ed4e1cc3b2eb54fdbc518b3ea6c6a26e0"
    },
    "source": {
      "ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean": "55350a5ee1418c5c51a899cc68d48b8bebdc00d89e5042df698650ed4467c529"
    }
  },
  {
    "commit": "5d56e251afd46a12b7c4210e9691d78aff05b56c",
    "file": "161812517283-H3-FBFC-Current-Phase-ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "fe6e65cf9d89feae2343cbf43ee2a5ba603427160d078adce863f50ad421cd6d",
    "members": 18,
    "sums": "ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.SHA256SUMS",
    "accept": "ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28;",
    "raw": {
      "ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.olean": "1690c032c3f387c4a0b60c5a5d87a9aa3a95b305f4e367292fd8542301c63cd3"
    },
    "source": {
      "ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean": "14b296d6b36746f086625616afbb4a054dab02f237b4fe9148efbd3e960ceefb"
    }
  },
  {
    "commit": "f3fc175641fe9d4065f5dfa429965968f3eec22f",
    "file": "161818149411-H3-FBFC-Native-Phase-Actual-Ready-PureOriginalFlexFinitePhaseEndpointCheckerDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "1c96590879841442e776ed98497db3cbb1605ae7756cfa19bb1fc7b90e890ccb",
    "members": 18,
    "sums": "PureOriginalFlexFinitePhaseEndpointCheckerDec28.SHA256SUMS",
    "accept": "PureOriginalFlexFinitePhaseEndpointCheckerDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalFlexFinitePhaseEndpointCheckerDec28;",
    "raw": {
      "PureOriginalFlexFinitePhaseEndpointCheckerDec28.olean": "aa08a3efdc8bc08a78db7264c255a5d60794bcb508127b21e934c0a79f38d9a2"
    },
    "source": {
      "PureOriginalFlexFinitePhaseEndpointCheckerDec28.lean": "5604f50af7a60e66035d95272089e71161b6df841acabbe1dbc1e2bd4ff1b06d"
    }
  },
  {
    "commit": "dea6318e1557b4fece2e85f3b6cd553d752d8802",
    "file": "161828768038-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "eb6dcdbe4f50909dff28fa6daa4cf16c0b3ec4ceaf08553d7bef042fe4585dc4",
    "members": 18,
    "sums": "ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.SHA256SUMS",
    "accept": "ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28;",
    "raw": {
      "ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.olean": "b8cf4ba4d6bdcae4d2c85efaf56f4b53d6c9428420e7bcacbc5c0857aed52b85"
    },
    "source": {
      "ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.lean": "3c7d0b6c581cb9275debb42d5adaebae218af44e2d1443a91dc2eb5e9cc33d64"
    }
  },
  {
    "commit": "0befeff054aaf73b1c2ec628821fb49c56d2b276",
    "file": "161828768038-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "5236b354e795e3db2cf1989e6051a7197dde585ed88a508adb42f9d575d693bc",
    "members": 18,
    "sums": "ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.SHA256SUMS",
    "accept": "ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28;",
    "raw": {
      "ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.olean": "54738631f8986207fbac8d3039766dc38251c7ec58bd9ae8ff06459697b46b92"
    },
    "source": {
      "ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.lean": "8fc15407cd1648fa0ca3e6a61706399f53812dfd44969e80f941516cf2f82932"
    }
  },
  {
    "commit": "cf2682d2f775c067dff78867a0f3ee44e012382f",
    "file": "161828768038-H3-FBFC-Native-Phase-Actual-Ready-H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "cd0f0fc8282a839b5a4148b2d2b47823be7bad7f26d79f02cd5cbf7bd9baee8d",
    "members": 18,
    "sums": "H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.SHA256SUMS",
    "accept": "H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28;",
    "raw": {
      "H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.olean": "585e65347d28608de90db35151e571230c0233521c3332063a66652460e4fad6"
    },
    "source": {
      "H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.lean": "5e9684b26e3347b39e540b9ee1cb842acd50d2615ae387bf9f49dac2308b2fca"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2-Strict-Type-Independent-K-Dec29R3.tar.xz.b64.txt",
    "sha": "94b64bdb760020580b0fb97b9232c22cc888e6b910dae14853b1b1eb1facffaa",
    "members": 18,
    "sums": "ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.SHA256SUMS",
    "accept": "ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2;",
    "raw": {
      "ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.olean": "c7070ba8e150ab2d78de282305c0d7f8a54032378b0a6708178a2655b91be331"
    },
    "source": {
      "ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.lean": "20aa0610d63c6b270b8e2cd7c541ea536d091422c1294cfab1a5940b036b5684"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29-Strict-Type-Independent-K-Dec29R3.tar.xz.b64.txt",
    "sha": "d0f049a9ff4fe8cb62bc438e13539959d0a929f449bb2f959f550a6076e48d47",
    "members": 18,
    "sums": "ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29.SHA256SUMS",
    "accept": "ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29;",
    "raw": {
      "ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29.olean": "9a5f0a92ddcea9aed3b4e8410528ff16537662dfd7f3824ed39373ef8d1499b2"
    },
    "source": {
      "ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29.lean": "b70a97b8d8b7a082568114223f883cb6fe5a19a8a6c65f7457e3a617cc2fd272"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-U5-Original-D0-Pure-PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28-Strict-Type-Independent-K-Dec29R3.tar.xz.b64.txt",
    "sha": "139a71433d0c4b170bc0c3b6da9bdc9c67b531072cc8d824c5010afba50fb03f",
    "members": 18,
    "sums": "PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28.SHA256SUMS",
    "accept": "PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28;",
    "raw": {
      "PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28.olean": "373f1b2e6420ac49b499b127001887c74524b7ba978e73de0fe34bd9eca68b5d"
    },
    "source": {
      "PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28.lean": "001e3ede577335857e225db1d557ac401d6780863edc7d5119951045bdd3a888"
    }
  },
  {
    "commit": "27f3590666c960504b56471ff7e288b1d3485c2c",
    "file": "161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt",
    "sha": "4cec6653fe2f9b5ec8f2491c63db84b948507e7e09e24c1ebcec4a55a3a7f652",
    "members": 17,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=4",
    "raw": {
      "FBFCWidthCoreScalarsDec28.olean": "79d49c04ef0c4aa9444048a44019f7b0c97c991686c00afd46f4b4516ba15866"
    },
    "source": {
      "FBFCWidthCoreScalarsDec28.lean": "948625deb56fda393c066c814774abe58bb24f11822883fc3d7c6ae1f316b892"
    }
  },
  {
    "commit": "946ef4605b5ec5adabb21b8a511abe3f82180b29",
    "file": "161637555680-H3-FBFC-Actual-Native-Original-Core-And-Accepted-Canonical-Packets-Imply-Existing-True-TwoLite40-Core-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "1158132989b0aa3ab63646cc5684a42d4a3f0c5a836ac07a14f9b25905e3e48a",
    "members": 24,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_original_core_implies_existing_true_external_TwoLite40_Core=accepted;",
    "raw": {
      "FBFCSelectedActualExternalTwoLite40CoreOnlyDec28.olean": "5d46f2653be2dca1c76d7cd3161b94bba6b7741e6a38417e5b3070080bf03810",
      "FBFCOriginalCoreToActualExternalTwoLite40CoreDec28.olean": "8871db50b727818993175b3022229393c49ff2d225e458aece73574f9dd487ed"
    }
  },
  {
    "commit": "f9c9b8511f08803e0f38d53245ba9fab4f387f6b",
    "file": "161696540940-H3-FBFC-Exact-Independent-All-Owner-TwoLite-Scalar-Room-Without-Width-Strict-Type-Independent-K-Dec28R3.tar.xz.b64.txt",
    "sha": "5b4b72cc2e21dbaa5c50ec930a90c620647c785b2d38da9cfb8c3418599778ac",
    "members": 15,
    "sums": "H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.SHA256SUMS",
    "accept": "H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.acceptance.log",
    "marker": "FBFC_BROAD_SCALAR_ROOM=accepted;",
    "raw": {
      "H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.olean": "5b9943816351b8c3aca7b3d66e5518bb06afccbff85091c6e8282a87ab3bcfd9"
    },
    "source": {
      "H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.lean": "5fb99fc4ee4aded5d90f130c794e3131f703af40d384da65e97198efac76f25c"
    }
  },
  {
    "commit": "41fd24935c129ec39722d115294ff3809abcc7f0",
    "file": "161645540391-H3-FBFC-Actual-Existing-External-TwoLite40-Complete-Canonical-Flow-Exact-Original-Geometry-Ready-Iff-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "042e7a8e7eb9661967f35c7acdcc1ba3f2d759ca801421807a7952b79b965cfd",
    "members": 23,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_external_TwoLite40_Core_complete_canonical_flow_and_original_geometry_conditions_iff=accepted;",
    "raw": {
      "FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28.olean": "2f370bd96e6dcdb7e8571fd0aeb9f17db0e4ada938bcad7e18764a64c02e3311"
    },
    "source": {
      "FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28.lean": "71334ee323cfada691912162039fd2a32b68169b08c022f102c4d468c1d10883"
    }
  },
  {
    "commit": "894317abadea365c49b3480926ef8ec634f70c53",
    "file": "161709628829-H3-FBFC-Actual-Broad-Literal-Native-V24Flux-And-Ruler-Conditional-Ready-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "cd475602c13807d887a4f4b51f7f13e89c7179ad0fb7ea2a6c9eacbd3068c8bf",
    "members": 24,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_ACTUAL_BROAD_LITERAL_FLUX_AND_RULER_ARGUMENTS_TO_ORIGINAL_READY=accepted;",
    "raw": {
      "ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4.olean": "2cfe6ef21375e65894fad627fde9c07c7db4cbbf912b5d7cc0d658b18597a256"
    },
    "source": {
      "ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4.lean": "84f4734e5ca2446b1bf36218a22a661b8e6275a3dc2561812086ef36eaa2ba8d"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Pure-Original-Quotient-Cover-H3OriginalBroadScalarAffinePhaseExactConstraintsDec28-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
    "sha": "d97ad102f6382866a4a61bb03c3a2640cb04eb763cf4484d37b171355e4a8c3c",
    "members": 18,
    "sums": "H3OriginalBroadScalarAffinePhaseExactConstraintsDec28.SHA256SUMS",
    "accept": "H3OriginalBroadScalarAffinePhaseExactConstraintsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3OriginalBroadScalarAffinePhaseExactConstraintsDec28;",
    "raw": {
      "H3OriginalBroadScalarAffinePhaseExactConstraintsDec28.olean": "49d585c087647bf33f8c7d8ca815632a7360cee00b7239c5bd5d90b02bc4d31c"
    },
    "source": {
      "H3OriginalBroadScalarAffinePhaseExactConstraintsDec28.lean": "55199c865b1d6f8092131edfed6025aee235474bc32999c35d1baeec4b405625"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Pure-Original-Quotient-Cover-H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
    "sha": "0b0fdcab810e7c622aa27d0a89c2efa98a296d81bf2a0767e672e1b767df84be",
    "members": 18,
    "sums": "H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28.SHA256SUMS",
    "accept": "H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28;",
    "raw": {
      "H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28.olean": "c6258bd9420d9d70e8fc582bba2d0508038f6ef97ee43b28703dce69604ea82f"
    },
    "source": {
      "H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28.lean": "813ddaa67bfe543e508fd5f02d69fbd2685f82b1f16b075f04f143ecdf988ee7"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Pure-Original-Quotient-Cover-PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
    "sha": "784953f1ff8e02d7f2645c2856026c39ade68cecc0e9af7c747fb10e40265577",
    "members": 18,
    "sums": "PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.SHA256SUMS",
    "accept": "PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28;",
    "raw": {
      "PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.olean": "2aae3ad0a7d9daec2018e018800acdc4194d40862549daf9215eaa27b6be852a"
    },
    "source": {
      "PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.lean": "dd09783aaf2c73f826172a5947545982139a711a37793d22eb52e0a9a8707064"
    }
  },
  {
    "commit": "e18f551234aeaa922a1278c757d99acbd5aaeccf",
    "file": "161881782675-H3-FBFC-Pure-Original-Quotient-Cover-PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
    "sha": "c5fb5fd04800349d795408116a9a4964da8aa95474a1ef868d36866024339f9d",
    "members": 18,
    "sums": "PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28.SHA256SUMS",
    "accept": "PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28;",
    "raw": {
      "PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28.olean": "1509f1a340c606e3f31e96982b9c3ace85815cc89746cfb98c10d010eae6c207"
    },
    "source": {
      "PureOriginalFiniteTaggedIntegerIntervalCoverSoundnessDec28.lean": "4cd8da4329770f7263c380965264689d7db5a666a0858130524761c589c6a309"
    }
  },
  {
    "commit": "1c2104037628548ff292349f4bcdf9e354776e07",
    "file": "161912029312-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28-Strict-Type-Independent-K-Dec29R4.tar.xz.b64.txt",
    "sha": "85f5ba4de0535f1f3f80ef2b6b00c26b7a17deecec380a8833301d35227d14cc",
    "members": 18,
    "sums": "ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.SHA256SUMS",
    "accept": "ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28;",
    "raw": {
      "ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.olean": "2b5b493accfb2880f4b700cff443ff131d858e9401f2c8b11e0b84da07f1d374"
    },
    "source": {
      "ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.lean": "13071a3355bee344bb17ecd33829f5ec8fa0a2db4811e00fb1a59b3f9fea7856"
    }
  },
  {
    "commit": "1c2104037628548ff292349f4bcdf9e354776e07",
    "file": "161912029312-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29-Strict-Type-Independent-K-Dec29R4.tar.xz.b64.txt",
    "sha": "808470d3075edc2ec6abd3f6dba5f5f6bb88881690af680c8bca8b245578a7f7",
    "members": 18,
    "sums": "ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.SHA256SUMS",
    "accept": "ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29;",
    "raw": {
      "ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.olean": "3824c1bd5890777d7f37e5921a30aa204b33fc9d29476014a2f214c123267a9c"
    },
    "source": {
      "ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.lean": "28dcdf8ed3ec32df433ff5d7c1ddd314eece80ec51ef389c9ebca33eae32666a"
    }
  },
  {
    "commit": "1c2104037628548ff292349f4bcdf9e354776e07",
    "file": "161912029312-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28-Strict-Type-Independent-K-Dec29R4.tar.xz.b64.txt",
    "sha": "a1d5e87c8d95fc8bc2fa060721e66a863f8392a69a8a69df6f56711591b900b8",
    "members": 18,
    "sums": "ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.SHA256SUMS",
    "accept": "ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28;",
    "raw": {
      "ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.olean": "f7894ab0860be79a5f2ead642d51edd5cb51545efbe17efdd99ebb5ca8ae6fe7"
    },
    "source": {
      "ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.lean": "012d592906e6e8063416c63b4f05efe2a943263095f3d84626a47a7e8935c1db"
    }
  },
  {
    "commit": "1c2104037628548ff292349f4bcdf9e354776e07",
    "file": "161912029312-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28-Strict-Type-Independent-K-Dec29R4.tar.xz.b64.txt",
    "sha": "1cbe0964ff16d488abc580b547600733aa0b138106dc338be6514ef3f504e670",
    "members": 18,
    "sums": "ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.SHA256SUMS",
    "accept": "ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28;",
    "raw": {
      "ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.olean": "4dc70da3968e60d9614619b050b79e9ddc227dc898c5ea2555219c97631ece11"
    },
    "source": {
      "ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.lean": "5540204e1505215cbbdc8c86947924c8dab42620aaed3eef7e9b184b7c69090b"
    }
  },
  {
    "commit": "1c2104037628548ff292349f4bcdf9e354776e07",
    "file": "161912029312-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28-Strict-Type-Independent-K-Dec29R4.tar.xz.b64.txt",
    "sha": "a33bedde01842e766e4e240dfce8627032cbbd0fcf2ee7023169577346a0ea50",
    "members": 18,
    "sums": "ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.SHA256SUMS",
    "accept": "ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28;",
    "raw": {
      "ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.olean": "0d2c7b375876fddf15d9b70fbeed7a673102db5502adb88db6e76d0134d0b0e2"
    },
    "source": {
      "ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.lean": "89bc857dcd7841abff30585edf446ebc1145454044c4c072a083f38693256bce"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "761f1cd6f5c10780eb76ec8aaee1b8d889ad26e6f55e6e28dcb8a2a3469191ba",
    "members": 18,
    "sums": "ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.SHA256SUMS",
    "accept": "ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28;",
    "raw": {
      "ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.olean": "0f0fdff67701ee3cbd20d709e951a3e3cbcb5fa9763d82fd629d43e6a189160a"
    },
    "source": {
      "ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.lean": "4e9c995db9205692799bfa8a28535a4a81b07b196655cbf3ab207e2c950d378f"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-Existing-CrossRange-Exact-Rank-Cost-H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "7ab91f331a5b0d19bf7e671db3799faf27fbf05cb20d837f5d16576de465b3b8",
    "members": 18,
    "sums": "H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.SHA256SUMS",
    "accept": "H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29;",
    "raw": {
      "H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.olean": "949085edba3887a2421da11b8a222261b3bc2f8b8625aa1be386a97e64449922"
    },
    "source": {
      "H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.lean": "0c4d1305d519fb4b1d3d94bc591b242f6615a0b8cb46d83909a5f12b71a10a7e"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourCertificateExactLiteralDataHeaderDec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "6cfc5ca02131a27396a7fd10c15e9f704ebf49466b2687e64a25fcaf926734a5",
    "members": 18,
    "sums": "PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.SHA256SUMS",
    "accept": "PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourCertificateExactLiteralDataHeaderDec29;",
    "raw": {
      "PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.olean": "c5be45fdce0a26273ba3b2eba8f5c21d4bb347bd99bea09cfb27031bfdbe6116"
    },
    "source": {
      "PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.lean": "bf51fa3140b7dfbe20a7df523e4b395900ebbfd5e19065f0c583338fffe53508"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "c2136c07addd3f1e1c064106f8350475a6acc876f2ae85a0672766b2b6429cc7",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.olean": "5f6d4496368e79be0b08bbbe14e11c0145dca40d91caa2fb0c2c7e1642dd9246"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.lean": "da0d97fd67782d948e75c7a7d1a528a004c898ea2220656b2ddd48d4860b3c30"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "afa5690c0804943e85d5ecf8e0d3b301ca6d7fadc641bde3a1182f0e84d02d91",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.olean": "12da762ec1a56d6a38e95076f9304724863fbbc6e3d387613915df22e86e46af"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.lean": "da2c5a3f9f5f6776888532d5df4655ec57fb8e7039c18a949ffa47d517df6325"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "d0bef0bf11954e02ccd64b55df6106a0c2136b4d66164c5ab61515db31481bfc",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.olean": "e22b0c5d935f495646fbb65ed686e0a8108380bc6775dca849402fb846b65325"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.lean": "761c7f51b905105ad229357880b8706ba5ca43e9cda458c121fda2c8006e1fd9"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "d286f1641ca399c80a4f2de1160a17c58c1ab05f6d6a8f551f5e6243ccb3f75b",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.olean": "64baf8ccd49b1f74bc12c74daed6dce732ed8cc5814e9248fdb0ef8a5f0d26ee"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.lean": "2f146af69ecb77a69679ce8f52dfe2b5faf8ebdb45ad424bdd2280ebbd0f6f58"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "7da4321549a12efccf7cb0de375e0d98188c2ef791565c1207d0e44490fc6c56",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.olean": "f433b9b8638ef43e08a29f25afb4e7aff2d32a7f43435a1c4b85d9a2d9381bef"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.lean": "0971cfbba1b69de6c94ddcf93b1f45d314ae3a4acea5f9513b1c0acdabe6be44"
    }
  },
  {
    "commit": "769d02a3ce019c5e9ab4781e05d598d24eecbaca",
    "file": "161931410659-H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz.b64.txt",
    "sha": "cc37bac99b4cee8eef484f73c611aa82d7bc2a3d14eb04c4bad97f410908b6d5",
    "members": 18,
    "sums": "PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.SHA256SUMS",
    "accept": "PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29;",
    "raw": {
      "PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.olean": "023a30cfa15cbca6fbb9ec48a72de7c56034acbf83d4619ca3b026049bd30bdc"
    },
    "source": {
      "PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.lean": "b30f30a81efdcb3de1c5d85f6560fa6c127aa2b0fa3d83938410b2f9b6a338ad"
    }
  },
  {
    "commit": "9f525a83acff5613a847650b1ef9244e98d72fb7",
    "file": "161943327657-H3-FBFC-Existing-CrossRange-Exact-Rank-Cost-ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29-Strict-Type-Independent-K-Dec29R6.tar.xz.b64.txt",
    "sha": "8655b630b088d44ac714ddf9945282b67b64b4f294716d5c76190f8539fd19d4",
    "members": 18,
    "sums": "ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.SHA256SUMS",
    "accept": "ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29;",
    "raw": {
      "ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.olean": "f5425f22fa7ac926f187b7907d838370f607ea1a263344a85dc03599166dfbba"
    },
    "source": {
      "ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.lean": "0513fbb51cd2d704ae2174bd81ce2f26c0deb13fb1aee2ff1c630ec01ea980ce"
    }
  },
  {
    "commit": "52a87858dc28db431a497854c5bb508b8ce75dae",
    "file": "161951874382-H3-FBFC-U5-Original-D0-Pure-Split-PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28-Strict-Type-Independent-K-Dec29R7.tar.xz.b64.txt",
    "sha": "2ca14debd728ed7c6bffa63f0a9293e54a0f0f9b85386640d423a90ca7f5443f",
    "members": 18,
    "sums": "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.SHA256SUMS",
    "accept": "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28;",
    "raw": {
      "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.olean": "5633ac3490a5c6ff1b67bec08855bf23559a1f20fb4587c228932cbd97746da1"
    },
    "source": {
      "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.lean": "f225e61066ae0d2035417e88541f2648020daa45af0be8fa3a223d15bcdfdbfc"
    }
  },
  {
    "commit": "65b19549bf6d78d1164f088ca4e8f3361c7e0474",
    "file": "162216546667-H3-FBFC-Original-Broad-Exact-Affine-ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2-Strict-Type-Independent-K-Dec29R9.tar.xz.b64.txt",
    "sha": "ee4b752532d4eedcedb0cd5c4908d0307556aa07174c8a199be0b22f027365e9",
    "members": 18,
    "sums": "ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.SHA256SUMS",
    "accept": "ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2;",
    "raw": {
      "ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.olean": "aeec87618dc6f5eedd5ca0951b7f906d8e36e0e0d077e00aeefa5d196f57bc93"
    },
    "source": {
      "ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean": "e703807fd7bdb4479b190b2eac9dd033040c7a9a83aa7d04767ab56e3b5ddb77"
    }
  },
  {
    "commit": "65b19549bf6d78d1164f088ca4e8f3361c7e0474",
    "file": "162216546667-H3-FBFC-Original-Broad-Exact-Affine-ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28-Strict-Type-Independent-K-Dec29R9.tar.xz.b64.txt",
    "sha": "83a3a558cb8fb68a541ed9415071c1582646945368c6ff6a08a0a5722d9ce6dd",
    "members": 18,
    "sums": "ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.SHA256SUMS",
    "accept": "ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28;",
    "raw": {
      "ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.olean": "d44d1f0f87b460f9203665a65b4f1286eaf3ccb8a15a7a1c45f2f68c5758442f"
    },
    "source": {
      "ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean": "af2d877e1d0fafe93a2e003e1f344fa6cecf21a83d7d7a926d166a2b5e384d5b"
    }
  },
  {
    "commit": "65b19549bf6d78d1164f088ca4e8f3361c7e0474",
    "file": "162216546667-H3-FBFC-Exact-Outer-Owner-Offset-Envelope-Strict-Type-Independent-K-Dec29R9.tar.xz.b64.txt",
    "sha": "2451c37cfe174b8a84eb1c53d7c28dc6abcd58b91f122cd9253c4149cf68f407",
    "members": 18,
    "sums": "H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.SHA256SUMS",
    "accept": "H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.acceptance.log",
    "marker": "FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29;",
    "raw": {
      "H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.olean": "13eda0f3c1734fe50b82075633c17ac110debde4833043026c4164d93fc69c90"
    },
    "source": {
      "H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.lean": "2caa7e66915107f0b36172deeab648f39a1a45edbc4818f9b29ac6354faa9c89"
    }
  }
]
PINS_EOF
mkdir donors
python3 - <<'FETCH'|tee all-native-flex-original-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re,time
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('exact-flex-core-parent-and-donor-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
     assert r.status==200;q=r.read(2400000);assert len(q)<2400000
    return base64.b64decode(b''.join(q.split()),validate=True)
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(2**attempt)
 if p.get('donor'):
  pieces=[]
  for part in p['parts']:
   raw=get(part['file']);assert len(raw)==part['bytes'] and H(raw)==part['sha'];pieces.append(raw)
  b=b''.join(pieces);assert len(b)==591852
 else:b=get(p['file'])
 assert H(b)==p['sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  if 'accept' in p:assert p['marker'] in t.extractfile(p['accept']).read().decode()
  for n,h in p.get('source',{}).items():assert H(t.extractfile(n).read())==h
  if p.get('donor'):assert len(t.extractfile('Flex40.lean').read())==24877 and H(t.extractfile('Flex40.lean').read())==p['source_sha']
  for n,h in p['raw'].items():
   raw=t.extractfile(n).read();assert H(raw)==h
   if p.get('donor'):
    assert n=='Flex40.olean' and len(raw)==2250728
    pathlib.Path('donors/'+n).write_bytes(raw)
   else:pathlib.Path(n).write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
FCT
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD


cat > ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean <<'EXACT_R8_SOURCE_0'
import H3OriginalBroadScalarAffinePhaseExactConstraintsDec28
import ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2
import ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
namespace RectangularH3.Backwards107.YearEnd

/-- Exact original broad scalar certificate, recovered from the affine
    truth of all original comparisons in the same actual rank-top phase.
    This supplies the literal input to the already verified genuine native
    V24Flux / TwoLite40 GridSpan proof; no physical supplier is assumed. -/
theorem actual_original_broad_scalar_certificate_from_exact_affine_phase
 (a t D u m:Nat)(ha:13≤a)(hu:u<a)(hm:D+1≤m)
 (core:PhaseRankCore a t D u m)(room:BroadPhaseLinearRoomDec28 a t D u m):
 ActualBroadOriginalTwoLiteScalarCertificateDec28 a (2*m-D) t (m*broadPhaseLoDec28 a D u):=by
 let b:=2*m-D
 let c:=L a b+t
 let r:=expected a b c
 let dl:=broadPhaseLoDec28 a D u
 let dh:=broadPhaseHiDec28 a D u
 let den:=L a b+c
 let sig:=r*den-a*b*c
 have ap:0<a:=by omega
 have hr:r=a*m+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m (by omega) hm core).1
 have mf:r/a=m:=by rw [hr,Nat.mul_add_div ap,Nat.div_eq_of_lt hu,Nat.add_zero]
 have leD:D≤2*m:=by omega
 have exactDegreeCancel (x:Nat):2*m+x-(2*m-D)=D+x:=by
   have e:2*m-D+D=2*m:=Nat.sub_add_cancel leD
   calc
     2*m+x-(2*m-D)=((2*m-D)+D)+x-(2*m-D):=by rw [e]
     _=D+x:=by rw [Nat.add_assoc,Nat.add_sub_cancel_left]
 have dLo:2*r/a-b=dl:=by
   change 2*r/a-(2*m-D)=D+(2*u)/a
   rw [hr,Nat.mul_add,Nat.mul_left_comm 2 a m,Nat.mul_add_div ap]
   exact exactDegreeCancel ((2*u)/a)
 have shift:2*(a*m+u)+a-1=a*(2*m)+(2*u+a-1):=by
   rw [Nat.mul_add,Nat.mul_left_comm 2 a m,Nat.add_assoc,Nat.add_sub_assoc (by omega:1≤2*u+a)]
 have dHi:(2*r+a-1)/a-b=dh:=by
   change (2*r+a-1)/a-(2*m-D)=D+(2*u+a-1)/a
   rw [hr,shift,Nat.mul_add_div ap]
   exact exactDegreeCancel ((2*u+a-1)/a)
 obtain ⟨⟨positive,seats,dim⟩,marks,flux,cell,cash⟩:=room
 change 0<dl at positive
 change 3*dh+1≤a-2+t at seats
 change 3*dh+2≤m at marks
 have dlohi:dl≤dh:=by
   dsimp [dl,dh,broadPhaseLoDec28,broadPhaseHiDec28]
   have z:=Nat.div_le_div_right (c:=a) (by omega:2*u≤2*u+a-1)
   omega
 have marklo:dl≤m:=by omega
 have bbound:b≤2*m:=by dsimp [b];omega
 have bwide:m+1≤b:=by dsimp [b];omega
 have cb:c-b=a-2+t:=by
   dsimp [c,L]
   omega
 have aM:4*m≤a*m:=Nat.mul_le_mul_right m (by omega)
 have rB:b+dh≤r:=by rw [hr];omega
 have rBL:b+dl≤r:=by omega
 have bI:(b:Int)=2*(m:Int)-D:=by
   dsimp [b]
   rw [Int.ofNat_sub (by omega:D≤2*m),Int.natCast_mul]; rfl
 have cI:(c:Int)=phaseC a t D m:=by
   change (((a+b-2+t):Nat):Int)=_
   rw [Int.natCast_add,Int.ofNat_sub (by omega:2≤a+b),Int.natCast_add,bI]
   unfold phaseC
   ring
 have rI:(r:Int)=phaseR a u m:=by rw [hr];simp [phaseR]
 have denI:(den:Int)=phaseDenom a t D m:=by
   have e:(den:Int)=(a:Int)+b+c-2:=by
     change (((a+b-2+c):Nat):Int)=_
     rw [Int.natCast_add,Int.ofNat_sub (by omega:2≤a+b),Int.natCast_add]
     omega
   rw [e,show (b:Int)=phaseB D m from bI,cI]
   exact phase_exact_original_denominator a t D m
 have bP:(b:Int)=phaseB D m:=bI
 have sI:((r*den:Nat):Int)-((a*b*c:Nat):Int)=phaseSlack a t D u m:=by
   simp only [Int.natCast_mul,rI,denI,bP,cI]
   exact phase_exact_original_signed_slack a t D u m
 have sg:=((phase_rank_core_iff_actual_slack_deficit a t D u m).mp core).1
 have prod:a*b*c≤r*den:=by omega
 have sigI:(sig:Int)=phaseSlack a t D u m:=by
   dsimp [sig]
   rw [Int.ofNat_sub prod,sI]
 have minCells:((r-b-dh:Nat):Int)=((a:Int)-2)*m+u+D-dh:=by
   rw [Int.ofNat_sub (by omega:dh≤r-b),Int.ofNat_sub (by omega:b≤r),bI,hr,Int.natCast_add,Int.natCast_mul]
   ring
 have maxCells:((r-b-dl:Nat):Int)=((a:Int)-2)*m+u+D-dl:=by
   rw [Int.ofNat_sub (by omega:dl≤r-b),Int.ofNat_sub (by omega:b≤r),bI,hr,Int.natCast_add,Int.natCast_mul]
   ring
 have llo:((c-b-dh:Nat):Int)=broadPhaseLowerSeatRoomDec28 a t D u:=by
   rw [cb,Int.ofNat_sub (by omega:dh≤a-2+t),Int.natCast_add,Int.ofNat_sub (by omega:2≤a)]; rfl
 have lhi:((c-b-dl-1:Nat):Int)=broadPhaseUpperSeatRoomDec28 a t D u-1:=by
   rw [cb,Int.ofNat_sub (by omega:1≤a-2+t-dl),Int.ofNat_sub (by omega:dl≤a-2+t),
     Int.natCast_add,Int.ofNat_sub (by omega:2≤a)]; rfl
 have fluxArg:((2*b+t+a-4:Nat):Int)=4*(m:Int)-2*D+t+a-4:=by
   rw [Int.ofNat_sub (by omega:4≤2*b+t+a)]
   simp only [Int.natCast_add,Int.natCast_mul]
   rw [bI]
   ring
 have fluxLhs:(((a-1)*(2*b+t+a-4)+4*a:Nat):Int)=
     ((a:Int)-1)*(4*(m:Int)-2*D+t+a-4)+4*a:=by
   rw [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (by omega:1≤a),fluxArg,Int.natCast_mul]; rfl
 have fluxRhs:((a*(m*dl+1):Nat):Int)=(a:Int)*((m:Int)*dl+1):=by
   simp only [Int.natCast_mul,Int.natCast_add]; rfl
 have fluxGood:(a-1)*(2*b+t+a-4)+4*a<a*(m*dl+1):=by
   have z:(((a-1)*(2*b+t+a-4)+4*a:Nat):Int)<((a*(m*dl+1):Nat):Int):=by
     rw [fluxLhs,fluxRhs]
     unfold broadPhaseFluxDifferenceDec28 at flux
     change 0<(a:Int)*((m:Int)*dl+1)-(((a:Int)-1)*(4*(m:Int)-2*D+t+a-4)+4*a) at flux
     omega
   omega
 have k:((b-(m+1):Nat):Int)=(m:Int)-D-1:=by
   rw [Int.ofNat_sub bwide,Int.natCast_add,bI]
   omega
 have cellGood:r-b-dl≤(b-(m+1))*(c-b-dh):=by
   have z:((r-b-dl:Nat):Int)≤(((b-(m+1))*(c-b-dh):Nat):Int):=by
     rw [maxCells,Int.natCast_mul,k,llo]
     unfold broadPhaseCellDifferenceDec28 at cell
     change 0≤((m:Int)-D-1)*broadPhaseLowerSeatRoomDec28 a t D u-(((a:Int)-2)*m+u+D-dl) at cell
     omega
   omega
 let C:=2*(m+1)+(c-b-dl-1)*dh
 let N:=r-b-dh
 have ci:(C:Int)=2*((m:Int)+1)+(broadPhaseUpperSeatRoomDec28 a t D u-1)*dh:=by
   dsimp [C]
   simp only [lhi]
 have ni:(N:Int)=((a:Int)-2)*m+u+D-dh:=minCells
 have cashExact:0<(a:Int)*((N:Int)-(C:Int))-(sig:Int):=by
   rw [ni,ci,sigI]
   unfold broadPhaseCashDifferenceDec28 at cash
   change 0<(a:Int)*(((a:Int)-2)*m+u+D-dh-(2*((m:Int)+1)+(broadPhaseUpperSeatRoomDec28 a t D u-1)*dh))-phaseSlack a t D u m at cash
   exact cash
 have pay:C≤N:=by
   by_contra! h
   have hz:(N:Int)-(C:Int)≤0:=by omega
   have bad:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤(a:Int)) hz
   have s0:0≤(sig:Int):=by omega
   omega
 have sigmaLt:sig<(N-C)*a:=by
   have z:(sig:Int)<((((N-C)*a):Nat):Int):=by
     rw [Int.natCast_mul,Int.ofNat_sub pay,Int.mul_comm ((N:Int)-(C:Int)) (a:Int)]
     omega
   omega
 have short:sig/a<N-C:=(Nat.div_lt_iff_lt_mul ap).mpr sigmaLt
 have cashGood:2*(m+1)+(c-b-dl-1)*dh+(sig/a+1)≤r-b-dh:=by
   change C+(sig/a+1)≤N
   omega
 unfold ActualBroadOriginalTwoLiteScalarCertificateDec28
 dsimp only
 change 13≤a∧1≤b∧b≤2*(r/a)∧r/a+1≤b∧
   (a-1)*(2*b+t+a-4)+4*a<a*(m*dl+1)∧
   b+(2*(r/a)-b)+2≤c∧b+(2*(r/a)-b)+2≤r∧m*dl≤(r/a)*(2*r/a-b)∧
   0<2*r/a-b∧3*((2*r+a-1)/a-b)+2≤r/a∧3*((2*r+a-1)/a-b)+1≤c-b∧
   r-b-(2*r/a-b)≤(b-(r/a+1))*(c-b-((2*r+a-1)/a-b))∧
   2*(r/a+1)+(c-b-(2*r/a-b)-1)*((2*r+a-1)/a-b)+(sig/a+1)≤r-b-((2*r+a-1)/a-b)
 rw [mf,dLo,dHi]
 refine ⟨ha,by omega,bbound,bwide,fluxGood,?_,?_,Nat.le_refl _,positive,marks,?_,cellGood,cashGood⟩
 · dsimp [b,c,L]
   omega
 · rw [hr]
   omega
 · rwa [cb]

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_broad_scalar_certificate_from_exact_affine_phase
EXACT_R8_SOURCE_0
printf '%s  %s\n' 'e703807fd7bdb4479b190b2eac9dd033040c7a9a83aa7d04767ab56e3b5ddb77' 'ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean'|sha256sum -c -

cat > AuditActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean <<'EXACT_R8_SOURCE_1'
import ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m:Nat)(ha:13≤a)(hu:u<a)(hm:D+1≤m)
 (core:PhaseRankCore a t D u m)(room:BroadPhaseLinearRoomDec28 a t D u m):
 ActualBroadOriginalTwoLiteScalarCertificateDec28 a (2*m-D) t (m*broadPhaseLoDec28 a D u) :=
  @actual_original_broad_scalar_certificate_from_exact_affine_phase a t D u m ha hu hm core room

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_broad_scalar_certificate_from_exact_affine_phase
EXACT_R8_SOURCE_1
printf '%s  %s\n' 'a054a197e3a471b080fdb05971dc29ce076fabae70a27eb09112643b3d3bc9de' 'AuditActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean'|sha256sum -c -

cat > ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean <<'EXACT_R8_SOURCE_2'
import ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28
namespace RectangularH3.Backwards107.YearEnd
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28

/-- Exact broad paid interval, intersecting only four scalar affine checks
    with the true numerical rank-top interval. Nothing here claims that
    absent historical guards have been verified. -/
def exactOriginalBroadPaidWindowDec28 (a t D u bmin bmax rmax:Nat):Window:=
 tightenAll (exactFinitePhaseWindowDec28 a t D u bmin bmax rmax)
   (broadPhaseLinearConstraintsDec28 a t D u)

theorem exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks
 (a t D u m bmin bmax rmax:Nat)(ha:13≤a)(ht:5≤t)
 (static:BroadPhaseStaticDec28 a t D u):
 contains (exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax) m↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax∧BroadPhaseLinearRoomDec28 a t D u m:=by
 unfold exactOriginalBroadPaidWindowDec28
 rw [tighten_all_contains_exactly,exact_original_finite_phase_window_iff_all_numeric_guards
   a t D u m bmin bmax rmax (by omega) (by omega) (by omega) (by omega)]
 rw [actual_broad_phase_room_iff_exact_four_affine_constraints a t D u m]
 exact ⟨fun h=>⟨h.1,static,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩

/-- On any actual finite B/C numeric point lying in this exact paid window,
    the original canonical Broad V24Flux scalar input is actually available.
    The already independent-K checked Grid theorem consumes this unchanged
    original physical certificate when the real native environment is joined. -/
theorem every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate
 (a t D u m bmin bmax rmax:Nat)(ha:13≤a)(ht:5≤t)(hu:u<a)
 (static:BroadPhaseStaticDec28 a t D u)
 (paid:contains (exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax) m):
 ActualBroadOriginalTwoLiteScalarCertificateDec28 a (2*m-D) t (m*broadPhaseLoDec28 a D u):=by
 have h := (exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks
   a t D u m bmin bmax rmax ha ht static).mp paid
 have d:D+1≤m:=by have z:=h.1.1;omega
 exact actual_original_broad_scalar_certificate_from_exact_affine_phase a t D u m ha hu d
   h.1.2.2.2.2.2.2.2.2 h.2

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks
#print axioms RectangularH3.Backwards107.YearEnd.every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate
EXACT_R8_SOURCE_2
printf '%s  %s\n' 'af2d877e1d0fafe93a2e003e1f344fa6cecf21a83d7d7a926d166a2b5e384d5b' 'ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean'|sha256sum -c -

cat > AuditActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean <<'EXACT_R8_SOURCE_3'
import ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m bmin bmax rmax:Nat)(ha:13≤a)(ht:5≤t)
 (static:BroadPhaseStaticDec28 a t D u):
 contains (exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax) m↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax∧BroadPhaseLinearRoomDec28 a t D u m :=
  @exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks a t D u m bmin bmax rmax ha ht static

example
 (a t D u m bmin bmax rmax:Nat)(ha:13≤a)(ht:5≤t)(hu:u<a)
 (static:BroadPhaseStaticDec28 a t D u)
 (paid:contains (exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax) m):
 ActualBroadOriginalTwoLiteScalarCertificateDec28 a (2*m-D) t (m*broadPhaseLoDec28 a D u) :=
  @every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate a t D u m bmin bmax rmax ha ht hu static paid

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks
#print axioms RectangularH3.Backwards107.YearEnd.every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate
EXACT_R8_SOURCE_3
printf '%s  %s\n' 'a6b03c2a24bc3310ae1a29ee909fa029e8fa43bf863fe587c1db888c7598b1f2' 'AuditActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean'|sha256sum -c -

cat > ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean <<'EXACT_R8_SOURCE_4'
import PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28
import ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29
import ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28
import ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28
import ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29
open H3OriginalFiniteTaggedIntervalCoverDec28
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd

/-- These are only the three genuine original geometric suppliers.
    An unresolved legacy/other family is explicitly unpaid; adding a
    tag requires its own real native theorem. -/
inductive OriginalFinitePaidTagDec29 where
 | flex
 | broad
 | crossRange (k:Nat)
 | unresolved

def originalFiniteBroadRunCheckDec29
 (a t D u bmin bmax rmax:Nat)(q:Run OriginalFinitePaidTagDec29):Bool:=
 let w:=exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax
 letI : Decidable (BroadPhaseStaticDec28 a t D u) := by unfold BroadPhaseStaticDec28;infer_instance
 letI : Decidable (contains w q.lo) := by unfold contains;infer_instance
 letI : Decidable (contains w q.hi) := by unfold contains;infer_instance
 decide (BroadPhaseStaticDec28 a t D u∧contains w q.lo∧contains w q.hi)

def originalFiniteCrossRunCheckDec29
 (a t D u k bmin bmax rmax:Nat)(q:Run OriginalFinitePaidTagDec29):Bool:=
 let w:=exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax
 letI : Decidable (contains w q.lo) := by unfold contains;infer_instance
 letI : Decidable (contains w q.hi) := by unfold contains;infer_instance
 decide (1≤k∧contains w q.lo∧contains w q.hi)

/-- Each tag uses its already proved exact endpoint criterion on the
    same original ordered owner phase; no generated label can declare
    itself paid and no unresolved historical guard is treated as false. -/
def originalFinitePaidRunCheckDec29
 (a t D u bmin bmax rmax:Nat)(q:Run OriginalFinitePaidTagDec29):Bool:=
 match q.tag with
 | .flex => actualFiniteFlexPaidSubintervalDec28 a t D u bmin bmax rmax q.lo q.hi
 | .broad => originalFiniteBroadRunCheckDec29 a t D u bmin bmax rmax q
 | .crossRange k => originalFiniteCrossRunCheckDec29 a t D u k bmin bmax rmax q
 | .unresolved => false

/-- Soundness of one actual paid tag, with the literal original geometric
    theorem types as the first three supplier arguments. The final stock
    installation must instantiate these by GridSpan and the actual original
    existing Flex40, V24Flux/TwoLite40 and CrossRange proof terms.
    Not a proof that every numerical run has a paid tag. -/
theorem actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a t D u m bmin bmax rmax:Nat)(ha:25≤a)(ht:5≤t)(hu:u<a)
 (q:Run OriginalFinitePaidTagDec29)
 (paid:originalFinitePaidRunCheckDec29 a t D u bmin bmax rmax q=true)
 (ml:q.lo≤m)(mh:m≤q.hi)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u):=by
 let b:=2*m-D
 let c:=L a b+t
 have d:D+1≤m:=by have h:=numeric.1;omega
 have hr:expected a b c=a*m+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m (by omega) d
     numeric.2.2.2.2.2.2.2.2).1
 change Grid a b c (a*m+u)
 cases htag:q.tag with
 | flex =>
   have p:actualFiniteFlexPaidSubintervalDec28 a t D u bmin bmax rmax q.lo q.hi=true:=by
     simpa only [originalFinitePaidRunCheckDec29,htag] using paid
   have ready:=actual_original_finite_paid_subinterval_provides_every_physical_ready
     a t D u bmin bmax rmax q.lo q.hi m (by omega) ht hu p ml mh
   rw [←hr]
   exact geometryFlex a b t ready
 | broad =>
   have p:originalFiniteBroadRunCheckDec29 a t D u bmin bmax rmax q=true:=by
     simpa only [originalFinitePaidRunCheckDec29,htag] using paid
   let w:=exactOriginalBroadPaidWindowDec28 a t D u bmin bmax rmax
   letI : Decidable (BroadPhaseStaticDec28 a t D u) := by unfold BroadPhaseStaticDec28; infer_instance
   letI : Decidable (contains w q.lo) := by unfold contains; infer_instance
   letI : Decidable (contains w q.hi) := by unfold contains; infer_instance
   have h:BroadPhaseStaticDec28 a t D u∧contains w q.lo∧contains w q.hi:=by
     unfold originalFiniteBroadRunCheckDec29 at p
     exact of_decide_eq_true p
   have loW:(q.lo:Int)≤m:=by omega
   have hiW:(m:Int)≤q.hi:=by omega
   have mem:contains w m:=⟨Int.le_trans h.2.1.1 loW,Int.le_trans hiW h.2.2.2⟩
   have receipt:=every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate
      a t D u m bmin bmax rmax (by omega) ht hu h.1 mem
   rw [←hr]
   exact @geometryBroad a b t (m*broadPhaseLoDec28 a D u) receipt
 | crossRange k =>
   have p:originalFiniteCrossRunCheckDec29 a t D u k bmin bmax rmax q=true:=by
     simpa only [originalFinitePaidRunCheckDec29,htag] using paid
   let w:=exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax
   letI : Decidable (contains w q.lo) := by unfold contains; infer_instance
   letI : Decidable (contains w q.hi) := by unfold contains; infer_instance
   have h:1≤k∧contains w q.lo∧contains w q.hi:=by
     unfold originalFiniteCrossRunCheckDec29 at p
     exact of_decide_eq_true p
   have loW:(q.lo:Int)≤m:=by omega
   have hiW:(m:Int)≤q.hi:=by omega
   have mem:contains w m:=⟨Int.le_trans h.2.1.1 loW,Int.le_trans hiW h.2.2.2⟩
   exact actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29
      Grid geometryCross a t D u m k bmin bmax rmax (by omega) ht h.1 mem
 | unresolved =>
   have bad:false=true:=by simpa only [originalFinitePaidRunCheckDec29,htag] using paid
   contradiction

/-- Each offset row covers a run of m with one exact quotient-defined
    original t. Only the intersection with the actual true-rank numeric
    window must have geometric pieces; empty intersections are harmless.
    This avoids requiring proof of a nonexistent original rank or a wrong
    width outside its true original scope. -/
structure OriginalFiniteOffsetRowDec29 where
 offset:Run Nat
 pieces:List (Run OriginalFinitePaidTagDec29)

def originalFiniteOffsetIntersectionCoverDec29
 (a D u bmin bmax rmax:Nat)(row:OriginalFiniteOffsetRowDec29):Bool:=
 let t:=row.offset.tag
 let w:=exactFinitePhaseWindowDec28 a t D u bmin bmax rmax
 let start:=max row.offset.lo w.lo.toNat
 let finish:=min row.offset.hi w.hi.toNat
 if w.lo≤w.hi ∧ 0≤w.hi ∧ start≤finish then
  row.pieces.all (originalFinitePaidRunCheckDec29 a t D u bmin bmax rmax) &&
    covers start finish row.pieces
 else true

def originalFiniteOffsetRowCheckDec29
 (a D u bmin bmax rmax:Nat)(row:OriginalFiniteOffsetRowDec29):Bool:=
 checkedOriginalOffsetRun a D u row.offset &&
   originalFiniteOffsetIntersectionCoverDec29 a D u bmin bmax rmax row

/-- The two accepted independent cover theorems meet at the same
    original m, not at every synthetic t or every individual r.
    All genuine paid tests and both contiguous-cover receipts remain
    explicit hypotheses. No data satisfying them has been asserted. -/
theorem actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a t D u m bmin bmax rmax start finish:Nat)(ha:25≤a)(ht:5≤t)(hu:u<a)
 (rows:List OriginalFiniteOffsetRowDec29)
 (all:rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax)=true)
 (cover:covers start finish (rows.map OriginalFiniteOffsetRowDec29.offset)=true)
 (mlo:start≤m)(mhi:m≤finish)(ePos:0<phaseDeficit a D u m)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u):=by
 let offs:=rows.map OriginalFiniteOffsetRowDec29.offset
 have offsetAll:offs.all (checkedOriginalOffsetRun a D u)=true:=by
   apply List.all_eq_true.mpr
   intro q hq
   dsimp only [offs] at hq
   obtain ⟨row,hr,e⟩:=List.mem_map.mp hq
   rw [←e]
   have h:originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax row=true:=
     List.all_eq_true.mp all row hr
   unfold originalFiniteOffsetRowCheckDec29 at h
   simp only [Bool.and_eq_true] at h
   exact h.1
 obtain ⟨q,hq,ql,qh,tag⟩:=original_true_rank_top_has_one_checked_offset_run_tag
    a t D u m start finish (by omega) offs offsetAll cover mlo mhi ePos
    numeric.2.2.2.2.2.2.2.2
 dsimp only [offs] at hq
 obtain ⟨row,hr,e⟩:=List.mem_map.mp hq
 have rowLo:row.offset.lo≤m:=by rw [e];exact ql
 have rowHi:m≤row.offset.hi:=by rw [e];exact qh
 have rowTag:row.offset.tag=t:=by rw [e];exact tag
 have rowGood:originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax row=true:=
   List.all_eq_true.mp all row hr
 unfold originalFiniteOffsetRowCheckDec29 at rowGood
 simp only [Bool.and_eq_true] at rowGood
 have pGood:originalFiniteOffsetIntersectionCoverDec29 a D u bmin bmax rmax row=true:=rowGood.2
 let w:=exactFinitePhaseWindowDec28 a t D u bmin bmax rmax
 let left:=max row.offset.lo w.lo.toNat
 let right:=min row.offset.hi w.hi.toNat
 have mem:contains w m:=
  (exact_original_finite_phase_window_iff_all_numeric_guards a t D u m bmin bmax rmax
    (by omega) (by omega) (by omega) (by omega)).mpr numeric
 have lW:w.lo.toNat≤m:=by have h:=mem.1;omega
 have hW:m≤w.hi.toNat:=by have h:=mem.2;omega
 have lM:left≤m:=by dsimp only [left];omega
 have hM:m≤right:=by dsimp only [right];omega
 have cond:w.lo≤w.hi∧0≤w.hi∧left≤right:=by
   have hl:=mem.1
   have hh:=mem.2
   exact ⟨hl.trans hh,by omega,by omega⟩
 unfold originalFiniteOffsetIntersectionCoverDec29 at pGood
 dsimp only at pGood
 rw [rowTag] at pGood
 change (if w.lo≤w.hi∧0≤w.hi∧left≤right then
   row.pieces.all (originalFinitePaidRunCheckDec29 a t D u bmin bmax rmax) &&
      covers left right row.pieces else true)=true at pGood
 rw [if_pos cond,Bool.and_eq_true] at pGood
 let G (x:Nat):Prop:=
   FiniteNumericPhaseDec28 a t D u x bmin bmax rmax→
   Grid a (2*x-D) (L a (2*x-D)+t) (a*x+u)
 have every:=actual_every_integer_in_finite_box_from_all_sound_tagged_runs
   row.pieces left right (originalFinitePaidRunCheckDec29 a t D u bmin bmax rmax)
   G pGood.1 pGood.2
   (fun part pGood x pmlo pmhi hnum=>actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29
     Grid geometryFlex geometryBroad geometryCross a t D u x bmin bmax rmax ha ht hu part pGood pmlo pmhi hnum)
 exact every m lM hM numeric
/-- Direct original rank-point consumer. The actual physical geometry inputs
    are exact types and the tagged cover is genuinely required; it is not
    inferred from the finite box bounds or from historical guard failures. -/
theorem actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a b c r bmin bmax rmax start finish:Nat)
 (ha:25≤a)(hab:a≤b)(ht:L a b+5≤c)(hbc:b<c)
 (hupper:c<(a-1)*(b-1))(hr:expected a b c=r)
 (hnext:r<expected a b (c+1))(hE:3*b<a*b-r)
 (hhalf:b≤2*(r/a))(hrpos:0<r)
 (blo:bmin≤b)(bhi:b≤bmax)(rhi:r≤rmax)
 (rows:List OriginalFiniteOffsetRowDec29)
 (all:let m:=r/a;let u:=r%a;let D:=2*m-b
   rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax)=true)
 (cover:covers start finish (rows.map OriginalFiniteOffsetRowDec29.offset)=true)
 (lo:start≤r/a)(hi:r/a≤finish):
 Grid a b c r:=by
 let m:=r/a
 let u:=r%a
 let D:=2*m-b
 let t:=c-L a b
 have h:=original_finite_rank_point_has_exact_phase_and_all_numeric_guards_dec29
   a b c r bmin bmax rmax (by omega) hab ht hbc hupper hr hnext hE hhalf hrpos blo bhi rhi
 change b=2*m-D∧c=L a b+t∧r=a*m+u∧u<a∧5≤t∧
   FiniteNumericPhaseDec28 a t D u m bmin bmax rmax at h
 obtain ⟨hb,hc,hm,hu,h5,guard⟩:=h
 have ep:0<phaseDeficit a D u m:=by
   have hq:=(phase_rank_core_iff_actual_slack_deficit a t D u m).mp guard.2.2.2.2.2.2.2.2
   have e:=hq.2.2.2.2
   have d:=guard.1
   unfold phaseB at e
   omega
 have g:=actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29
   Grid geometryFlex geometryBroad geometryCross a t D u m bmin bmax rmax start finish
   ha h5 hu rows all cover lo hi ep guard
 change Grid a (2*m-D) (L a (2*m-D)+t) (a*m+u) at g
 rw [←hb,←hc,←hm] at g
 exact g

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29
EXACT_R8_SOURCE_4
printf '%s  %s\n' 'c7b01c088081f9848667dc8c09a9d640e805a981658976cedef8a1aefa6336ca' 'ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean'|sha256sum -c -

cat > AuditActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean <<'EXACT_R8_SOURCE_5'
import ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29
open H3OriginalFiniteTaggedIntervalCoverDec28
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
example
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a t D u m bmin bmax rmax:Nat)(ha:25≤a)(ht:5≤t)(hu:u<a)
 (q:Run OriginalFinitePaidTagDec29)
 (paid:originalFinitePaidRunCheckDec29 a t D u bmin bmax rmax q=true)
 (ml:q.lo≤m)(mh:m≤q.hi)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u) :=
 @actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29 Grid geometryFlex geometryBroad geometryCross a t D u m bmin bmax rmax ha ht hu q paid ml mh numeric

example
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a t D u m bmin bmax rmax start finish:Nat)(ha:25≤a)(ht:5≤t)(hu:u<a)
 (rows:List OriginalFiniteOffsetRowDec29)
 (all:rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax)=true)
 (cover:covers start finish (rows.map OriginalFiniteOffsetRowDec29.offset)=true)
 (mlo:start≤m)(mhi:m≤finish)(ePos:0<phaseDeficit a D u m)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u) :=
 @actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29 Grid geometryFlex geometryBroad geometryCross a t D u m bmin bmax rmax start finish ha ht hu rows all cover mlo mhi ePos numeric

example
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a b c r bmin bmax rmax start finish:Nat)
 (ha:25≤a)(hab:a≤b)(ht:L a b+5≤c)(hbc:b<c)
 (hupper:c<(a-1)*(b-1))(hr:expected a b c=r)
 (hnext:r<expected a b (c+1))(hE:3*b<a*b-r)
 (hhalf:b≤2*(r/a))(hrpos:0<r)
 (blo:bmin≤b)(bhi:b≤bmax)(rhi:r≤rmax)
 (rows:List OriginalFiniteOffsetRowDec29)
 (all:let m:=r/a;let u:=r%a;let D:=2*m-b
   rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax)=true)
 (cover:covers start finish (rows.map OriginalFiniteOffsetRowDec29.offset)=true)
 (lo:start≤r/a)(hi:r/a≤finish):
 Grid a b c r :=
 @actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29 Grid geometryFlex geometryBroad geometryCross
 a b c r bmin bmax rmax start finish ha hab ht hbc hupper hr hnext hE hhalf hrpos blo bhi rhi rows all cover lo hi

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29
EXACT_R8_SOURCE_5
printf '%s  %s\n' '139c2a0e4975df0fe09357d81ee9f41a551cb92dd916fe2b9e8cc0d779c8ba3f' 'AuditActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean'|sha256sum -c -

cat > H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.lean <<'EXACT_R8_OUTER_SOURCE_0'
import H3OriginalTrueRankTopExactOffsetQuotientAndMonotoneWindowDec28
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28

namespace H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28

/-- For a fixed true owner key (a,D,u), the complete width/rank envelope,
    excluding synthetic offsets t<5 before we require quotient run coverage.
    No physical or historical gate is implicitly assumed. -/
def originalFiniteOuterOwnerConstraintsDec29 (a D u bmin bmax rmax:Int):List Constraint:=
 [⟨2,-D,a⟩,⟨2,-D,bmin⟩,⟨-2,D+bmax,0⟩,
  ⟨-a,rmax-u,0⟩,⟨a,deficitOffset a D u,1⟩,
  ⟨2*(a*D+2*u)-5*a,
    (a*D+2*u)*(a-D-2)-5*deficitOffset a D u,0⟩]

def exactOriginalFiniteOuterOwnerWindowDec29 (a D u bmin bmax rmax:Int):Window:=
 tightenAll ⟨D+1,rmax⟩ (originalFiniteOuterOwnerConstraintsDec29 a D u bmin bmax rmax)

theorem original_finite_offset_at_least_five_affine_difference_dec29 (a D u m:Int):
 phaseOffsetNumeratorDec28 a D u m - 5*phaseDeficit a D u m =
 (2*(a*D+2*u)-5*a)*m+
 ((a*D+2*u)*(a-D-2)-5*deficitOffset a D u):=by
 unfold phaseOffsetNumeratorDec28 phaseDeficit
 ring

/-- This iff is deliberately just the outer envelope. Its endpoint quotient
    is defined at actual positive E throughout. Strict upper and exact rank
    remain tested by the accepted inner numeric window for each t. -/
theorem exact_original_outer_owner_window_iff_width_rank_and_defined_offset_dec29
 (a D u m bmin bmax rmax:Int)(ha:4≤a)(hd:0≤D)(hu:0≤u):
 contains (exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax) m ↔
 D+1≤m∧a≤phaseB D m∧bmin≤phaseB D m∧phaseB D m≤bmax∧
 phaseR a u m≤rmax∧0<phaseDeficit a D u m∧
 5≤phaseOffsetNumeratorDec28 a D u m/phaseDeficit a D u m:=by
 unfold exactOriginalFiniteOuterOwnerWindowDec29
 rw [tighten_all_contains_exactly]
 simp only [contains,originalFiniteOuterOwnerConstraintsDec29,List.forall_mem_cons,satisfies,
   Int.neg_mul]
 constructor
 · rintro ⟨⟨lo,_⟩,ab,blo,bhi,rhi,ep,last,_⟩
   have ep':0<phaseDeficit a D u m:=by unfold phaseDeficit;omega
   have lq:5≤phaseOffsetNumeratorDec28 a D u m/phaseDeficit a D u m:=
     (Int.le_ediv_iff_mul_le ep').mpr (by
       have e:=original_finite_offset_at_least_five_affine_difference_dec29 a D u m
       omega)
   refine ⟨lo,?_,?_,?_,?_,ep',lq⟩
   · unfold phaseB;omega
   · unfold phaseB;omega
   · unfold phaseB;omega
   · unfold phaseR;omega
 · rintro ⟨lo,ab,blo,bhi,rhi,ep,lt⟩
   have nn:0≤m:=by omega
   have am:m≤a*m:=by
     have q:=Int.mul_le_mul_of_nonneg_right (by omega:1≤a) nn
     simpa only [Int.one_mul] using q
   have mh:m≤rmax:=by unfold phaseR at rhi;omega
   change a≤2*m-D at ab
   change bmin≤2*m-D at blo
   change 2*m-D≤bmax at bhi
   change a*m+u≤rmax at rhi
   have ee:1≤a*m+deficitOffset a D u:=by unfold phaseDeficit at ep;omega
   have leN:5*phaseDeficit a D u m≤phaseOffsetNumeratorDec28 a D u m:=
     (Int.le_ediv_iff_mul_le ep).mp lt
   have e:=original_finite_offset_at_least_five_affine_difference_dec29 a D u m
   refine ⟨⟨lo,mh⟩,by omega,by omega,by omega,by omega,ee,by omega,?_⟩
   intro q hq
   cases hq

/-- Every true phase of the actual rank-top local box lies in precisely the
    outer envelope, so a later run checker need not cover nonexistent t<5. -/
theorem original_true_phase_belongs_to_the_checked_outer_owner_window_dec29
 (a t D u m bmin bmax rmax:Int)(ha:4≤a)(ht:5≤t)(hd:0≤D)(hu:0≤u)
 (num:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 contains (exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax) m:=by
 obtain ⟨mlo,ab,blo,bhi,_,rhi,_,_,core⟩:=num
 have q:=(phase_rank_core_iff_actual_slack_deficit a t D u m).mp core
 have e:=q.2.2.2.2
 have ep:0<phaseDeficit a D u m:=by omega
 have tq:=phase_true_offset_is_exact_quotient a t D u m ep core
 exact (exact_original_outer_owner_window_iff_width_rank_and_defined_offset_dec29
   a D u m bmin bmax rmax ha hd hu).mpr ⟨mlo,ab,blo,bhi,rhi,ep,by omega⟩

/-- Primitive finite outer key bounds for actual Euclidean owner data.
    The range of D starts at zero; the positive branch may then take 1≤D.
    This establishes membership bounds only, not coverage of all keys. -/
theorem original_finite_true_euclidean_key_has_the_literal_rank_cap_bound_dec29
 (a D u m r rmax:Nat)(ha:4≤a)(hu:u<a)(hd:D+1≤m)
 (eq:r=a*m+u)(rr:r≤rmax):
 u<a ∧ D<rmax/a ∧ m≤rmax/a:=by
 have am:a*m≤rmax:=by omega
 have mm:m≤rmax/a:=(Nat.le_div_iff_mul_le (by omega:0<a)).mpr (by
   rw [Nat.mul_comm]
   exact am)
 exact ⟨hu,by omega,mm⟩

/-- Only nonempty natural intersections of the exact outer window need a
    contiguous cover; every actual rank point supplies both endpoints. -/
theorem original_natural_outer_owner_point_has_checked_run_boundaries_dec29
 (w:Window)(m:Nat)(h:contains w (m:Int)):
 w.lo.toNat≤m ∧ m≤w.hi.toNat ∧ w.lo≤w.hi ∧ 0≤w.hi:=by
 change w.lo≤(m:Int)∧(m:Int)≤w.hi at h
 exact ⟨by omega,by omega,by omega,by omega⟩

end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_finite_offset_at_least_five_affine_difference_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_outer_owner_window_iff_width_rank_and_defined_offset_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_true_phase_belongs_to_the_checked_outer_owner_window_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_finite_true_euclidean_key_has_the_literal_rank_cap_bound_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_natural_outer_owner_point_has_checked_run_boundaries_dec29
EXACT_R8_OUTER_SOURCE_0
printf '%s  %s\n' '2caa7e66915107f0b36172deeab648f39a1a45edbc4818f9b29ac6354faa9c89' 'H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.lean'|sha256sum -c -

cat > AuditH3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.lean <<'EXACT_R8_OUTER_SOURCE_1'
import H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
#check (original_finite_offset_at_least_five_affine_difference_dec29 :
 ∀a D u m:Int, phaseOffsetNumeratorDec28 a D u m-5*phaseDeficit a D u m=
  (2*(a*D+2*u)-5*a)*m+((a*D+2*u)*(a-D-2)-5*deficitOffset a D u))
#check (exact_original_outer_owner_window_iff_width_rank_and_defined_offset_dec29 :
 ∀ (a D u m bmin bmax rmax : Int), (4 ≤ a) → (0 ≤ D) → (0 ≤ u) →
 (contains (exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax) m↔
 D+1≤m∧a≤phaseB D m∧bmin≤phaseB D m∧phaseB D m≤bmax∧
 phaseR a u m≤rmax∧0<phaseDeficit a D u m∧
 5≤phaseOffsetNumeratorDec28 a D u m/phaseDeficit a D u m))
#check (original_true_phase_belongs_to_the_checked_outer_owner_window_dec29 :
 ∀a t D u m bmin bmax rmax:Int,4≤a→5≤t→0≤D→0≤u→
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax→
 contains (exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax) m)
#check (original_finite_true_euclidean_key_has_the_literal_rank_cap_bound_dec29 :
 ∀ (a D u m r rmax : Nat), (4 ≤ a) → (u < a) → (D + 1 ≤ m) → (r = a*m+u) → (r ≤ rmax) →
 u<a∧D<rmax/a∧m≤rmax/a)
#check (original_natural_outer_owner_point_has_checked_run_boundaries_dec29 :
 ∀(w:Window)(m:Nat),contains w (m:Int)→
 w.lo.toNat≤m∧m≤w.hi.toNat∧w.lo≤w.hi∧0≤w.hi)
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_finite_offset_at_least_five_affine_difference_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_outer_owner_window_iff_width_rank_and_defined_offset_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_true_phase_belongs_to_the_checked_outer_owner_window_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_finite_true_euclidean_key_has_the_literal_rank_cap_bound_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_natural_outer_owner_point_has_checked_run_boundaries_dec29
EXACT_R8_OUTER_SOURCE_1
printf '%s  %s\n' '0d2fe0db1290614d8a4d6ecdfeefe0ad7b8d0b47cfee13bd33e5f732bcad9017' 'AuditH3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.lean'|sha256sum -c -

cat > ActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29.lean <<'EXACT_R8_OUTER_SOURCE_2'
import H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29
import ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29

open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28
open H3OriginalFiniteTaggedIntervalCoverDec28
namespace RectangularH3.Backwards107.YearEnd

/-- One exact checked ledger for a single original (a,D,u) key.
    Empty real outer intervals need no runs. Otherwise both old actual
    quotient and geometry run checks are required, with exact endpoints. -/
def originalFiniteOwnerKeyLedgerCheckDec29
 (a D u bmin bmax rmax:Nat)(rows:List OriginalFiniteOffsetRowDec29):Bool:=
 let w:=exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax
 let lo:=w.lo.toNat
 let hi:=w.hi.toNat
 if w.lo≤w.hi∧0≤w.hi∧lo≤hi then
  rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax) &&
    covers lo hi (rows.map OriginalFiniteOffsetRowDec29.offset)
 else true

/-- This only checks membership of an actual rank point in the exact supplied
    ledger and consumes already verified three-geometry soundness. Without
    checked ledger data no unconditional finite closure has been asserted. -/
theorem actual_original_rank_point_from_checked_owner_key_ledger_dec29
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometryFlex:∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t=true→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryBroad:∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))
 (geometryCross:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))
 (a b c r bmin bmax rmax:Nat)
 (ha:25≤a)(hab:a≤b)(ht:L a b+5≤c)(hbc:b<c)
 (hupper:c<(a-1)*(b-1))(hr:expected a b c=r)
 (hnext:r<expected a b (c+1))(hE:3*b<a*b-r)
 (hhalf:b≤2*(r/a))(hrpos:0<r)
 (blo:bmin≤b)(bhi:b≤bmax)(rhi:r≤rmax)
 (rows:List OriginalFiniteOffsetRowDec29)
 (ledger:originalFiniteOwnerKeyLedgerCheckDec29 a (2*(r/a)-b) (r%a) bmin bmax rmax rows=true):
 Grid a b c r:=by
 let m:=r/a
 let u:=r%a
 let D:=2*m-b
 let t:=c-L a b
 let w:=exactOriginalFiniteOuterOwnerWindowDec29 a D u bmin bmax rmax
 have h:=original_finite_rank_point_has_exact_phase_and_all_numeric_guards_dec29
   a b c r bmin bmax rmax (by omega) hab ht hbc hupper hr hnext hE hhalf hrpos blo bhi rhi
 change b=2*m-D∧c=L a b+t∧r=a*m+u∧u<a∧5≤t∧
   FiniteNumericPhaseDec28 a t D u m bmin bmax rmax at h
 obtain ⟨_,_,_,_,h5,num⟩:=h
 have hw:contains w (m:Int):=
   original_true_phase_belongs_to_the_checked_outer_owner_window_dec29
    a t D u m bmin bmax rmax (by omega) (by omega) (by omega) (by omega) num
 obtain ⟨ml,mh,ord,pos⟩:=original_natural_outer_owner_point_has_checked_run_boundaries_dec29 w m hw
 have good:w.lo≤w.hi∧0≤w.hi∧w.lo.toNat≤w.hi.toNat:=⟨ord,pos,by omega⟩
 unfold originalFiniteOwnerKeyLedgerCheckDec29 at ledger
 change (if w.lo≤w.hi∧0≤w.hi∧w.lo.toNat≤w.hi.toNat then
     rows.all (originalFiniteOffsetRowCheckDec29 a D u bmin bmax rmax) &&
       covers w.lo.toNat w.hi.toNat (rows.map OriginalFiniteOffsetRowDec29.offset)
   else true)=true at ledger
 rw [if_pos good,Bool.and_eq_true] at ledger
 exact actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29
   Grid geometryFlex geometryBroad geometryCross
   a b c r bmin bmax rmax w.lo.toNat w.hi.toNat
   ha hab ht hbc hupper hr hnext hE hhalf hrpos blo bhi rhi rows ledger.1 ledger.2 ml mh

/-- Proof data can be split by actual a and D blocks. The finite key ranges
    are the actual r-cap Euclidean ranges. Neither a generated missing row
    nor an unchecked fallback value constitutes a proof. -/
def originalFinitePositiveOwnerAxisCheckDec29
 (a bmin bmax rmax:Nat)(rows:Nat→Nat→List OriginalFiniteOffsetRowDec29):Bool:=
 (List.range' 1 (rmax/a-1)).all (fun D=>
  (List.range a).all (fun u=>
   originalFiniteOwnerKeyLedgerCheckDec29 a D u bmin bmax rmax (rows D u)))

theorem original_checked_positive_owner_axis_provides_every_actual_key_dec29
 (a D u bmin bmax rmax:Nat)(hp:1≤D)(hd:D<rmax/a)(hu:u<a)
 (rows:Nat→Nat→List OriginalFiniteOffsetRowDec29)
 (h:originalFinitePositiveOwnerAxisCheckDec29 a bmin bmax rmax rows=true):
 originalFiniteOwnerKeyLedgerCheckDec29 a D u bmin bmax rmax (rows D u)=true:=by
 have dm:D∈List.range' 1 (rmax/a-1):=List.mem_range'_1.mpr ⟨hp,by omega⟩
 have um:u∈List.range a:=List.mem_range.mpr hu
 exact List.all_eq_true.mp (List.all_eq_true.mp h D dm) u um

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_checked_owner_key_ledger_dec29
#print axioms RectangularH3.Backwards107.YearEnd.original_checked_positive_owner_axis_provides_every_actual_key_dec29
EXACT_R8_OUTER_SOURCE_2
printf '%s  %s\n' 'bed8312adbd969917e9aad8279848d4eaab8e82aee3114283b9261df9f44d04b' 'ActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29.lean'|sha256sum -c -

cat > AuditActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29.lean <<'EXACT_R8_OUTER_SOURCE_3'
import ActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29
namespace RectangularH3.Backwards107.YearEnd
#check (actual_original_rank_point_from_checked_owner_key_ledger_dec29 :
 ∀(Grid:Nat→Nat→Nat→Nat→Prop),
 (∀a b t,actualFlex40CompleteIntervalBoolDec28 a b t = true → 
    let c:=L a b+t;Grid a b c (expected a b c))→
 (∀{a b t A:Nat},ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A→
    let c:=L a b+t;Grid a b c (expected a b c))→
 (∀{a b c:Nat},19≤a→a≤b→L a b≤c→
    2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→Grid a b c (expected a b c))→
 ∀a b c r bmin bmax rmax:Nat,25≤a→a≤b→L a b+5≤c→b<c→
 c<(a-1)*(b-1) → (expected a b c = r) → r<expected a b (c+1)→3*b<a*b-r→
 b≤2*(r/a)→0<r→bmin≤b→b≤bmax → (r ≤ rmax) → 
 ∀(rows:List OriginalFiniteOffsetRowDec29),
 originalFiniteOwnerKeyLedgerCheckDec29 a (2*(r/a)-b) (r%a) bmin bmax rmax rows = true → 
 Grid a b c r)
#check (original_checked_positive_owner_axis_provides_every_actual_key_dec29 :
 ∀a D u bmin bmax rmax:Nat,1≤D→D<rmax/a→u<a→
 ∀(rows:Nat→Nat→List OriginalFiniteOffsetRowDec29),
 originalFinitePositiveOwnerAxisCheckDec29 a bmin bmax rmax rows = true → 
 originalFiniteOwnerKeyLedgerCheckDec29 a D u bmin bmax rmax (rows D u) = true)
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_checked_owner_key_ledger_dec29
#print axioms RectangularH3.Backwards107.YearEnd.original_checked_positive_owner_axis_provides_every_actual_key_dec29
EXACT_R8_OUTER_SOURCE_3
printf '%s  %s\n' '987157a28079eed186229af165136d96a54c8ec293495b256c21fd562d990572' 'AuditActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29.lean'|sha256sum -c -

# Independent stages are not discarded when an unrelated source diagnostic fails.
# A dependent stage may only consume distinct actual K-accepted raw parents.
run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log)
 if [[ "$T" == H3OriginalNativeFB5556ExactFullExternalIntersectionDec29 || "$T" == H3NativeFC13070PureExactIntersectionDec29 ]];then files+=(old-accepted-cap-pure-load-only.log);fi
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
if test -f PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.olean && test -f ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.olean && test -f ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.olean && test -f ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.olean && test -f ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.olean;then run_stage ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29 H3-FBFC-Exact-Three-Geometry-Tagged-Run-Cover-ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29-Strict-Type-Independent-K-Dec29R10.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29 RectangularH3.Backwards107.YearEnd.actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29 RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29;fi
if test -f H3OriginalFiniteExactOuterOwnerPhaseOffsetEnvelopeDec29.olean && test -f ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.actual-K-accepted;then run_stage ActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29 H3-FBFC-Exact-Positive-Owner-Key-Ledger-Conditional-Grid-Consumer-Strict-Type-Independent-K-Dec29R10.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_checked_owner_key_ledger_dec29 RectangularH3.Backwards107.YearEnd.original_checked_positive_owner_axis_provides_every_actual_key_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalPositiveOwnerKeyLedgerConsumesExactThreeGeometryRankPointDec29;fi

# Independent tiny pure native intersection algebra, never run old parent proofs.
python3 - <<'OLDCAPPIN' | tee old-accepted-cap-pure-load-only.log
import urllib.request,base64,hashlib,tarfile,io,pathlib
H=lambda x:hashlib.sha256(x).hexdigest()
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/e4632d36b597faa1774ec737a99f5857b9ffef12/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161648337483-H3-Native-A949-B5618-ACTUAL-Exact-Conditional-Box-Algebra-Pure-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt'
with urllib.request.urlopen(url,timeout=60) as r:
 q=base64.b64decode(b''.join(r.read().split()),validate=True)
assert len(q)==44036 and H(q)=='a387355e354718b5e900cfbdd062f4334f71c6a7dacaf25e02760655892a6c11'
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 sums=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(sums)==15
 for l in sums:
  h,n=l.split('  ',1);assert H(z.extractfile(n).read())==h
 name='H3ExactNativeCapProofAlgebraDec28.olean';raw=z.extractfile(name).read()
 assert H(raw)=='69816071364a4e813bdc44d7edccbe2b56c433084246be5a3189ec9a6d2cd243'
 assert H(z.extractfile('acceptance.log').read())=='14e4b1366aa1e89f26854866adbfcd45cb48a741fcc036c0cac17c12bae4d269'
 pathlib.Path(name).write_bytes(raw)
 print('OLD_ACCEPTED_PURE_CAP_ALGEBRA_LOAD_ONLY',name,len(raw),H(raw),'all 15 checked')
OLDCAPPIN
cat > H3OriginalNativeFB5556ExactFullExternalIntersectionDec29.lean <<'PURE_SOURCE_0'
import H3ExactNativeCapProofAlgebraDec28
namespace H3NativeFB5556IntersectDec29
open H3ExactNativeCapProofAlgebraDec28

def Inter (S E : Pred) : Pred := fun a b r => S a b r ∧ E a b r

/-- Keep the full native input, the original cap and all nonhits.  No information
about any particular rank point is assumed.  At the native graft the two
external parameters must be supplied by the genuine FB193 theorem and literal
external box membership, not by a finite enumeration. -/
theorem exact_current_B_iff_literal_original_external_intersection_dec29
    (O N six chart quota dual parity E : Pred)
    (compatible : ∀ S, Box O S ↔ Box N S)
    (earlyEq : ∀ S, Box N S ↔ Box N (Early six chart S))
    (quotaEq : ∀ S, (∀ a b r, S a b r → 13 ≤ a) → (Box N S ↔ Box N (Quota quota S)))
    (dualEq : ∀ S, Box N S ↔ Box N (Dual dual S))
    (parityEq : ∀ S, Box N S ↔ Box N (Parity parity S))
    (extEq : Box O WholeB ↔ Box O E)
    (extSub : ∀ a b r, E a b r → Cap WholeB 5556 a b r) :
    Box N (CurrentB six chart quota dual parity) ↔
      Box N (Inter (CurrentB six chart quota dual parity) E) := by
  constructor
  · intro all a b r h
    exact all a b r h.1
  · intro onBoth
    have lower : ∀ a b r, Early six chart E a b r → 13 ≤ a := by
      intro a b r p
      exact Nat.le_trans (by decide : 13 ≤ 25) (extSub a b r p.1.1).1.1
    have extFiltered : Box N E ↔ Box N (Parity parity (Reg six chart quota dual E)) :=
      (earlyEq E).trans ((quotaEq (Early six chart E) lower).trans
        ((dualEq (Quota quota (Early six chart E))).trans
          (parityEq (Reg six chart quota dual E))))
    have filtered : Box N (Parity parity (Reg six chart quota dual E)) := by
      intro a b r q
      obtain ⟨⟨⟨⟨⟨he,s⟩,ch⟩,qu,ca,cb⟩,du⟩,pa⟩ := q
      obtain ⟨whole,cap⟩ := extSub a b r he
      have reg : Reg six chart quota dual WholeB a b r :=
        ⟨⟨⟨⟨whole,s⟩,ch⟩,qu,ca,cb⟩,du⟩
      exact onBoth a b r ⟨⟨⟨reg,Nat.le_trans cap (by decide : 5556 ≤ 7195)⟩,pa⟩,he⟩
    have external : Box O E := (compatible E).mpr (extFiltered.mpr filtered)
    have nativeAll : Box N WholeB := (compatible WholeB).mp (extEq.mpr external)
    intro a b r p
    exact nativeAll a b r p.1.1.1.1.1.1

#print axioms exact_current_B_iff_literal_original_external_intersection_dec29
end H3NativeFB5556IntersectDec29
PURE_SOURCE_0
printf '%s  %s\n' 'c4bf015221e56169a41d6ec5eae4397af2f1c9d638bfec110d6c395db91e269f' 'H3OriginalNativeFB5556ExactFullExternalIntersectionDec29.lean'|sha256sum -c -
cat > AuditH3OriginalNativeFB5556ExactFullExternalIntersectionDec29.lean <<'PURE_SOURCE_1'
import H3OriginalNativeFB5556ExactFullExternalIntersectionDec29
open H3ExactNativeCapProofAlgebraDec28 H3NativeFB5556IntersectDec29

example (O N six chart quota dual parity E : Pred)
    (compat : ∀ X, Box O X ↔ Box N X)
    (e : ∀ X, Box N X ↔ Box N (Early six chart X))
    (q : ∀ X, (∀ a b r, X a b r → 13 ≤ a) → (Box N X ↔ Box N (Quota quota X)))
    (d : ∀ X, Box N X ↔ Box N (Dual dual X))
    (p : ∀ X, Box N X ↔ Box N (Parity parity X))
    (equiv : Box O WholeB ↔ Box O E)
    (sub : ∀ a b r, E a b r → Cap WholeB 5556 a b r) :
    Box N (CurrentB six chart quota dual parity) ↔
    Box N (fun a b r => CurrentB six chart quota dual parity a b r ∧ E a b r) :=
  exact_current_B_iff_literal_original_external_intersection_dec29
    O N six chart quota dual parity E compat e q d p equiv sub

#print axioms H3NativeFB5556IntersectDec29.exact_current_B_iff_literal_original_external_intersection_dec29
PURE_SOURCE_1
printf '%s  %s\n' 'cf3c8b36dcb7fbb9127118e8a2f290733be324f6930404329e4ced72f0d57489' 'AuditH3OriginalNativeFB5556ExactFullExternalIntersectionDec29.lean'|sha256sum -c -
cat > H3NativeFC13070PureExactIntersectionDec29.lean <<'PURE_SOURCE_2'
import H3ExactNativeCapProofAlgebraDec28
namespace H3NativeFC13070PureExactIntersectionDec29
open H3ExactNativeCapProofAlgebraDec28

def WholeC : Pred := fun a b r =>
  25 ≤ a ∧ a ≤ 47 ∧ 4*a ≤ b ∧ b < 400*a ∧ b ≤ 18799 ∧ r ≤ 827155
def WidthAndRank : Pred := fun a b r =>
  WholeC a b r ∧ b < 16*a ∧ b ≤ 751 ∧ r ≤ 25116
def ShortOutsidePeak (peak : Pred) : Pred := fun a b r =>
  WidthAndRank a b r ∧ ¬peak a b r
def CompleteOriginalCurrent (six chart quota dual initial peak : Pred) : Pred :=
  Parity initial (Reg six chart quota dual (ShortOutsidePeak peak))
def Inter (A B : Pred) : Pred := fun a b r => A a b r ∧ B a b r

/-- The same native Need, arbitrary actual genuine external E, no new geometry.
At real use, extEq must be provided by Window63.activeC and the exact four
actual old charge box equivalences. Need includes every original rank window,
Q193, physical roster and G nonhit. No computed list can replace the geometric
widePay and peakPay proofs. -/
theorem exact_original_current_finite_C_iff_native_external_intersection_dec29
    (O N six chart quota dual initial peak E : Pred)
    (compatible : ∀ S, Box O S ↔ Box N S)
    (earlyEq : ∀ S, Box N S ↔ Box N (Early six chart S))
    (quotaEq : ∀ S, (∀ a b r, S a b r → 13 ≤ a) → (Box N S ↔ Box N (Quota quota S)))
    (dualEq : ∀ S, Box N S ↔ Box N (Dual dual S))
    (initialEq : ∀ S, Box N S ↔ Box N (Parity initial S))
    (extEq : Box O WholeC ↔ Box O E)
    (extBounds : ∀ a b r, E a b r → WholeC a b r ∧ b < 440 ∧ r ≤ 13070)
    (widePay : ∀ a b r, E a b r → 16*a ≤ b → N a b r)
    (peakPay : ∀ a b r, WholeC a b r → peak a b r → N a b r) :
    Box N (CompleteOriginalCurrent six chart quota dual initial peak) ↔
      Box N (Inter (CompleteOriginalCurrent six chart quota dual initial peak) E) := by
  constructor
  · intro all a b r h
    exact all a b r h.1
  · intro onBoth
    have lo : ∀ a b r, Early six chart E a b r → 13 ≤ a := by
      intro a b r p
      exact Nat.le_trans (by decide : 13 ≤ 25) (extBounds a b r p.1.1).1.1
    have extFiltered : Box N E ↔ Box N (Parity initial (Reg six chart quota dual E)) :=
      (earlyEq E).trans ((quotaEq (Early six chart E) lo).trans
        ((dualEq (Quota quota (Early six chart E))).trans
          (initialEq (Reg six chart quota dual E))))
    have filtered : Box N (Parity initial (Reg six chart quota dual E)) := by
      intro a b r q
      obtain ⟨⟨⟨⟨⟨he,s⟩,ch⟩,qu,ca,cb⟩,du⟩,ini⟩ := q
      obtain ⟨whole,width,rank⟩ := extBounds a b r he
      by_cases w : 16*a ≤ b
      · exact widePay a b r he w
      by_cases p : peak a b r
      · exact peakPay a b r whole p
      have narrow : ShortOutsidePeak peak a b r :=
        ⟨⟨whole,Nat.lt_of_not_ge w,Nat.le_trans (Nat.le_of_lt width) (by decide : 440 ≤ 751),
          Nat.le_trans rank (by decide : 13070 ≤ 25116)⟩,p⟩
      have sameRegular : Reg six chart quota dual (ShortOutsidePeak peak) a b r :=
        ⟨⟨⟨⟨narrow,s⟩,ch⟩,qu,ca,cb⟩,du⟩
      exact onBoth a b r ⟨⟨sameRegular,ini⟩,he⟩
    have ext : Box O E := (compatible E).mpr (extFiltered.mpr filtered)
    have nativeAll : Box N WholeC := (compatible WholeC).mp (extEq.mpr ext)
    intro a b r p
    exact nativeAll a b r p.1.1.1.1.1.1.1

#print axioms exact_original_current_finite_C_iff_native_external_intersection_dec29
end H3NativeFC13070PureExactIntersectionDec29
PURE_SOURCE_2
printf '%s  %s\n' '5944c503ea5c29c606b58550d058f36ee2aded126ca54bdcb635ff7b5c70ce1c' 'H3NativeFC13070PureExactIntersectionDec29.lean'|sha256sum -c -
cat > AuditH3NativeFC13070PureExactIntersectionDec29.lean <<'PURE_SOURCE_3'
import H3NativeFC13070PureExactIntersectionDec29
open H3ExactNativeCapProofAlgebraDec28 H3NativeFC13070PureExactIntersectionDec29
example (O N six chart quota dual initial peak E : Pred)
    (compatible : ∀ S, Box O S ↔ Box N S)
    (earlyEq : ∀ S, Box N S ↔ Box N (Early six chart S))
    (quotaEq : ∀ S, (∀ a b r, S a b r → 13 ≤ a) → (Box N S ↔ Box N (Quota quota S)))
    (dualEq : ∀ S, Box N S ↔ Box N (Dual dual S))
    (initialEq : ∀ S, Box N S ↔ Box N (Parity initial S))
    (extEq : Box O WholeC ↔ Box O E)
    (extBounds : ∀ a b r, E a b r → WholeC a b r ∧ b < 440 ∧ r ≤ 13070)
    (widePay : ∀ a b r, E a b r → 16*a ≤ b → N a b r)
    (peakPay : ∀ a b r, WholeC a b r → peak a b r → N a b r) :
    Box N (CompleteOriginalCurrent six chart quota dual initial peak) ↔
      Box N (fun a b r => CompleteOriginalCurrent six chart quota dual initial peak a b r ∧ E a b r) :=
  exact_original_current_finite_C_iff_native_external_intersection_dec29
    O N six chart quota dual initial peak E compatible earlyEq quotaEq dualEq initialEq extEq extBounds widePay peakPay

#print axioms H3NativeFC13070PureExactIntersectionDec29.exact_original_current_finite_C_iff_native_external_intersection_dec29
PURE_SOURCE_3
printf '%s  %s\n' 'ceea98ea35e4eae5568e14d170b1fb00a62533ecfaf9165326e7f5e6ea0922b2' 'AuditH3NativeFC13070PureExactIntersectionDec29.lean'|sha256sum -c -
run_stage H3OriginalNativeFB5556ExactFullExternalIntersectionDec29 H3-FB5556-Exact-External-Intersection-Pure-Strict-Type-Independent-K-Dec29R10.tar.xz H3NativeFB5556IntersectDec29.exact_current_B_iff_literal_original_external_intersection_dec29 || true
run_stage H3NativeFC13070PureExactIntersectionDec29 H3-FC13070-Exact-External-Intersection-Pure-Strict-Type-Independent-K-Dec29R10.tar.xz H3NativeFC13070PureExactIntersectionDec29.exact_original_current_finite_C_iff_native_external_intersection_dec29 || true
printf 'EXACT_R10_COVER_LEDGER_BC_PURE_NEW_ACTUAL_K_TOTAL '; find . -maxdepth 1 -name '*.actual-K-accepted' | wc -l
