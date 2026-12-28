#!/usr/bin/env bash
# Exact stronger existing CrossRange rank-cost, Broad scalar, actual Flex subinterval, split old four-vector data, and conditional true-run cover. No accepted proof replay.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-exact-enough-broad-cover-split-r5'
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


cat > ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.lean <<'EXACT_R5_SOURCE_0'
import ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28

/-- A paid subinterval can be strictly smaller than the actual full numerical
    phase window, so phases with one unpaid full endpoint do not force
    recomputation of all middle integer ranks. Its two endpoints are original
    exact rank-top points and retain the same owner/remainder/dimensions. -/
def actualFiniteFlexPaidSubintervalDec28
 (a t D u bmin bmax rmax lo hi:Nat):Bool:=
 let q:=exactFinitePhaseWindowDec28 a t D u bmin bmax rmax
 decide (q.lo≤(lo:Int)∧(hi:Int)≤q.hi∧lo≤hi) &&
   (check a t D u lo && check a t D u hi)

theorem actual_original_finite_paid_subinterval_provides_every_physical_ready
 (a t D u bmin bmax rmax lo hi m:Nat)(ha:4≤a)(ht:5≤t)(hu:u<a)
 (paid:actualFiniteFlexPaidSubintervalDec28 a t D u bmin bmax rmax lo hi=true)
 (ml:lo≤m)(mh:m≤hi):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true:=by
 let q:=exactFinitePhaseWindowDec28 (a:Int) t D u bmin bmax rmax
 change (decide (q.lo≤(lo:Int)∧(hi:Int)≤q.hi∧lo≤hi) &&
     (check a t D u lo && check a t D u hi))=true at paid
 simp only [Bool.and_eq_true] at paid
 have bound:=of_decide_eq_true paid.1
 have checks:=paid.2
 have ap:(4:Int)≤a:=by omega
 have tp:(5:Int)≤t:=by omega
 have dp:(0:Int)≤D:=by omega
 have up:(0:Int)≤u:=by omega
 have exactMem(z:Int):contains q z↔FiniteNumericPhaseDec28 a t D u z bmin bmax rmax:=
   exact_original_finite_phase_window_iff_all_numeric_guards a t D u z bmin bmax rmax ap tp dp up
 have low:FiniteNumericPhaseDec28 a t D u lo bmin bmax rmax:=
   (exactMem lo).mp ⟨bound.1,by have h:=bound.2.1;have h2:=bound.2.2;omega⟩
 have high:FiniteNumericPhaseDec28 a t D u hi bmin bmax rmax:=
   (exactMem hi).mp ⟨by have h:=bound.1;have h2:=bound.2.2;omega,bound.2.1⟩
 have dlo:D+1≤lo:=by have h:=low.1;omega
 have c0:PhaseRankCore a t D u lo:=low.2.2.2.2.2.2.2.2
 have c1:PhaseRankCore a t D u hi:=high.2.2.2.2.2.2.2.2
 exact actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints
   a t D u lo m hi ha hu dlo ml mh c0 c1 checks.1 checks.2

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_subinterval_provides_every_physical_ready
EXACT_R5_SOURCE_0
printf '%s  %s\n' '4e9c995db9205692799bfa8a28535a4a81b07b196655cbf3ab207e2c950d378f' 'ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.lean'|sha256sum -c -

cat > AuditActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.lean <<'EXACT_R5_SOURCE_1'
import ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u bmin bmax rmax lo hi m:Nat)(ha:4≤a)(ht:5≤t)(hu:u<a)
 (paid:actualFiniteFlexPaidSubintervalDec28 a t D u bmin bmax rmax lo hi=true)
 (ml:lo≤m)(mh:m≤hi):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true :=
  @actual_original_finite_paid_subinterval_provides_every_physical_ready a t D u bmin bmax rmax lo hi m ha ht hu paid ml mh

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_subinterval_provides_every_physical_ready
EXACT_R5_SOURCE_1
printf '%s  %s\n' '4b4b15741d6f2230d4afbba9df3a7210ab13287d5352d65b0fadf90f469bd19a' 'AuditActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.lean'|sha256sum -c -

cat > H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.lean <<'EXACT_R5_SOURCE_2'
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28
namespace H3OriginalRankTopPhaseAffineNumericWindowDec28

/-- Exact scalar witness for the existing actual Broad331.enough and CrossRange.extendGrid.
    Unlike the older sufficient CrossRange.extendWitness product guard, k*c≤r
    does not lose the original expected-rank ceiling step. Both comparisons
    are affine in the same genuine original width m.
    The parity is that of the same original l=a+b-2 with b=2m-D. -/
def originalCrossRangeExactRankCostAffineConstraintsDec29 (a t D u k:Nat):List Constraint:=
 [⟨(a:Int)-2*k,(u:Int)-(k:Int)*((a:Int)-D-2+t),0⟩,
  ⟨-2,(k:Int)*((k:Int)-1)-(a:Int)+D-((a+D)%2:Nat)-10,0⟩]

def OriginalCrossRangeExactRankCostPhaseDec29 (a t D u m k:Nat):Prop:=
 let b:=2*m-D
 let l:=a+b-2
 let c:=l+t
 k*c≤a*m+u∧2*((l+1)/2)+12≤k*(k-1)

theorem original_cross_range_exact_rank_cost_iff_affine_constraints_dec29
 (a t D u m k:Nat)(ha:2≤a)(hm:D≤2*m)(hk:1≤k):
 OriginalCrossRangeExactRankCostPhaseDec29 a t D u m k ↔
 ∀q∈originalCrossRangeExactRankCostAffineConstraintsDec29 a t D u k,satisfies q m:=by
 let b:=2*m-D
 let l:=a+b-2
 let c:=l+t
 have heq:l+D+2=a+2*m:=by dsimp [l,b];omega
 have parity:l%2=(a+D)%2:=by omega
 have ceilExact:2*((l+1)/2)=l+l%2:=by omega
 have bi:(b:Int)=2*(m:Int)-D:=by
   change (((2*m-D):Nat):Int)=_
   simp [Int.ofNat_sub hm]
 have li:(l:Int)=(a:Int)+2*m-D-2:=by
   change (((a+b-2):Nat):Int)=_
   rw [Int.ofNat_sub (by omega:2≤a+b),Int.natCast_add,bi]
   omega
 have ci:(c:Int)=(a:Int)+2*m-D-2+t:=by
   change (((l+t):Nat):Int)=_
   rw [Int.natCast_add,li]
 have prodI:((a*m+u:Nat):Int)-((k*c:Nat):Int)=
    ((a:Int)-2*k)*m+((u:Int)-(k:Int)*((a:Int)-D-2+t)):=by
   simp only [Int.natCast_mul,Int.natCast_add,ci]
   ring
 have costI:((k*(k-1):Nat):Int)-((2*((l+1)/2)+12:Nat):Int)=
    -2*(m:Int)+((k:Int)*((k:Int)-1)-(a:Int)+D-((a+D)%2:Nat)-10):=by
   rw [ceilExact,parity]
   simp only [Int.natCast_mul,Int.ofNat_sub hk,Int.natCast_add,li]
   ring
 unfold OriginalCrossRangeExactRankCostPhaseDec29
 change k*c≤a*m+u∧2*((l+1)/2)+12≤k*(k-1)↔_
 simp only [originalCrossRangeExactRankCostAffineConstraintsDec29,List.forall_mem_cons,satisfies]
 rw [←prodI,←costI]
 constructor
 · rintro ⟨p,q⟩
   refine ⟨by omega,by omega,?_⟩
   intro x hx
   cases hx
 · rintro ⟨p,q,_⟩
   exact ⟨by omega,by omega⟩

/-- A single exact intersection of the genuine finite-rank phase with the
    exact rank and rounded cost for one fixed original k. It neither assumes a numerical
    phase is all paid nor discards any original old scope condition. -/
def exactOriginalCrossRangeRankCostPaidWindowDec29
 (a t D u k bmin bmax rmax:Nat):Window:=
 tightenAll (exactFinitePhaseWindowDec28 a t D u bmin bmax rmax)
  (originalCrossRangeExactRankCostAffineConstraintsDec29 a t D u k)

theorem exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
 (a t D u m k bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)(hk:1≤k):
 contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax∧
 OriginalCrossRangeExactRankCostPhaseDec29 a t D u m k:=by
 unfold exactOriginalCrossRangeRankCostPaidWindowDec29
 rw [tighten_all_contains_exactly,exact_original_finite_phase_window_iff_all_numeric_guards
   a t D u m bmin bmax rmax (by omega) (by omega) (by omega) (by omega)]
 constructor
 · rintro ⟨numeric,guards⟩
   have d:D≤2*m:=by have h:=numeric.1;omega
   exact ⟨numeric,(original_cross_range_exact_rank_cost_iff_affine_constraints_dec29
     a t D u m k (by omega) d hk).mpr guards⟩
 · rintro ⟨numeric,guards⟩
   have d:D≤2*m:=by have h:=numeric.1;omega
   exact ⟨numeric,(original_cross_range_exact_rank_cost_iff_affine_constraints_dec29
     a t D u m k (by omega) d hk).mp guards⟩

end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_cross_range_exact_rank_cost_iff_affine_constraints_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
EXACT_R5_SOURCE_2
printf '%s  %s\n' '0c4d1305d519fb4b1d3d94bc591b242f6615a0b8cb46d83909a5f12b71a10a7e' 'H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.lean'|sha256sum -c -

cat > AuditH3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.lean <<'EXACT_R5_SOURCE_3'
import H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29
open H3ExactIntegerAffineWindowSolverDec28
namespace H3OriginalRankTopPhaseAffineNumericWindowDec28
example (a t D u m k:Nat)(ha:2≤a)(hm:D≤2*m)(hk:1≤k):
 OriginalCrossRangeExactRankCostPhaseDec29 a t D u m k ↔
 ∀q∈originalCrossRangeExactRankCostAffineConstraintsDec29 a t D u k,satisfies q m :=
 @original_cross_range_exact_rank_cost_iff_affine_constraints_dec29 a t D u m k ha hm hk
example (a t D u m k bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)(hk:1≤k):
 contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax∧OriginalCrossRangeExactRankCostPhaseDec29 a t D u m k :=
 @exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
 a t D u m k bmin bmax rmax ha ht hk
end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.original_cross_range_exact_rank_cost_iff_affine_constraints_dec29
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
EXACT_R5_SOURCE_3
printf '%s  %s\n' 'c1ddb4986114ffa49848d1e55b6fea2784a20a59fb8e47a675b1e8eebcd478bb' 'AuditH3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.lean'|sha256sum -c -

cat > ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.lean <<'EXACT_R5_SOURCE_4'
import H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29
import ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- The literal original Broad331.enough test, at the same expected rank.
    Its full truth is equivalent to at least one affine k-window, because
    k=floor(expected/c) attains the greatest possible rounded cost. No
    additional sufficient product inequality or geometric assumption. -/
theorem actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29
 (a t D u m bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 let q:=expected a b c/c
 (2*((L a b+1)/2)+12≤q*(q-1))↔
 ∃k:Nat,1≤k∧contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m:=by
 let b:=2*m-D
 let c:=L a b+t
 let r:=expected a b c
 let q:=r/c
 change (2*((L a b+1)/2)+12≤q*(q-1))↔_
 have d:D+1≤m:=by have h:=numeric.1;omega
 have cp:0<c:=by dsimp [b,c,L];omega
 have eq:r=a*m+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m (by omega) d
    numeric.2.2.2.2.2.2.2.2).1
 constructor
 · intro h
   have pos:1≤q:=by
     by_contra! z
     have e:q=0:=by omega
     rw [e] at h
     omega
   have kvol:q*c≤r:=by
     rw [Nat.mul_comm]
     exact Nat.mul_div_le r c
   refine ⟨q,pos,(exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
     a t D u m q bmin bmax rmax ha ht pos).mpr ⟨numeric,?_⟩⟩
   change q*c≤a*m+u∧2*((L a b+1)/2)+12≤q*(q-1)
   rw [←eq]
   exact ⟨kvol,h⟩
 · rintro ⟨k,pos,pay⟩
   have h:OriginalCrossRangeExactRankCostPhaseDec29 a t D u m k:=
     ((exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
       a t D u m k bmin bmax rmax ha ht pos).mp pay).2
   change k*c≤a*m+u∧2*((L a b+1)/2)+12≤k*(k-1) at h
   have v:k*c≤r:=by rw [eq];exact h.1
   have kq:k≤q:=(Nat.le_div_iff_mul_le cp).mpr v
   exact h.2.trans (Nat.mul_le_mul kq (Nat.sub_le_sub_right kq 1))

/-- Exact old CrossRange.extendGrid type with Broad331.enough unfolded only
    in its proof input. A later stock-kernel graft must attach the actual
    verified original theorem, not replace it by a new geometry assumption. -/
theorem actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29
 (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometry:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
   2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→
   Grid a b c (expected a b c))
 (a t D u m k bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)(hk:1≤k)
 (paid:contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u):=by
 let b:=2*m-D
 let c:=L a b+t
 obtain ⟨numeric,_⟩:=
  (exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29
   a t D u m k bmin bmax rmax ha ht hk).mp paid
 have d:D+1≤m:=by have h:=numeric.1;omega
 have ab:a≤b:=by
   have x:=numeric.2.1
   unfold phaseB at x
   dsimp [b]
   omega
 have eq:expected a b c=a*m+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m (by omega) d
    numeric.2.2.2.2.2.2.2.2).1
 have enough:2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1):=
   (actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29
      a t D u m bmin bmax rmax ha ht numeric).mpr ⟨k,hk,paid⟩
 change Grid a b c (a*m+u)
 rw [←eq]
 exact @geometry a b c ha ab (by dsimp [c];omega) enough

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29
EXACT_R5_SOURCE_4
printf '%s  %s\n' '01e0577d06ee298419ca475e57e838dc895ef333c131f291516a0237464ee3e2' 'ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.lean'|sha256sum -c -

cat > AuditActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.lean <<'EXACT_R5_SOURCE_5'
import ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
example (a t D u m bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)
 (numeric:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax):
 let b:=2*m-D
 let c:=L a b+t
 let q:=expected a b c/c
 (2*((L a b+1)/2)+12≤q*(q-1))↔
 ∃k:Nat,1≤k∧contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m:=
 @actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29
 a t D u m bmin bmax rmax ha ht numeric
example (Grid:Nat→Nat→Nat→Nat→Prop)
 (geometry:∀{a b c:Nat},19≤a→a≤b→L a b≤c→
   2*((L a b+1)/2)+12≤(expected a b c/c)*(expected a b c/c-1)→
   Grid a b c (expected a b c))
 (a t D u m k bmin bmax rmax:Nat)(ha:19≤a)(ht:5≤t)(hk:1≤k)
 (paid:contains (exactOriginalCrossRangeRankCostPaidWindowDec29 a t D u k bmin bmax rmax) m):
 let b:=2*m-D
 let c:=L a b+t
 Grid a b c (a*m+u):=
 @actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29
 Grid geometry a t D u m k bmin bmax rmax ha ht hk paid
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29
EXACT_R5_SOURCE_5
printf '%s  %s\n' 'ebd3de1408be220722dec9b2cc21439d8657cdfbb160e5a826414c3f33efd5e1' 'AuditActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.lean'|sha256sum -c -

cat > ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean <<'EXACT_R5_SOURCE_6'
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
 have dLo:2*r/a-b=dl:=by
   dsimp [dl,broadPhaseLoDec28,b]
   rw [hr,Nat.mul_add,Nat.mul_left_comm 2 a m,Nat.mul_add_div ap]
   omega
 have shift:2*(a*m+u)+a-1=a*(2*m)+(2*u+a-1):=by
   rw [Nat.mul_add,Nat.mul_left_comm 2 a m,Nat.add_assoc,Nat.add_sub_assoc (by omega:1≤2*u+a)]
 have dHi:(2*r+a-1)/a-b=dh:=by
   dsimp [dh,broadPhaseHiDec28,b]
   rw [hr,shift,Nat.mul_add_div ap]
   omega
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
   rw [Int.ofNat_sub (by omega:D≤2*m),Int.natCast_mul] <;> rfl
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
   rw [cb,Int.ofNat_sub (by omega:dh≤a-2+t),Int.natCast_add,Int.ofNat_sub (by omega:2≤a)] <;> rfl
 have lhi:((c-b-dl-1:Nat):Int)=broadPhaseUpperSeatRoomDec28 a t D u-1:=by
   rw [cb,Int.ofNat_sub (by omega:1≤a-2+t-dl),Int.ofNat_sub (by omega:dl≤a-2+t),
     Int.natCast_add,Int.ofNat_sub (by omega:2≤a)] <;> rfl
 have fluxArg:((2*b+t+a-4:Nat):Int)=4*(m:Int)-2*D+t+a-4:=by
   rw [Int.ofNat_sub (by omega:4≤2*b+t+a)]
   simp only [Int.natCast_add,Int.natCast_mul]
   rw [bI]
   ring
 have fluxLhs:(((a-1)*(2*b+t+a-4)+4*a:Nat):Int)=
     ((a:Int)-1)*(4*(m:Int)-2*D+t+a-4)+4*a:=by
   rw [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (by omega:1≤a),fluxArg,Int.natCast_mul] <;> rfl
 have fluxRhs:((a*(m*dl+1):Nat):Int)=(a:Int)*((m:Int)*dl+1):=by
   simp only [Int.natCast_mul,Int.natCast_add]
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
   simp only [Int.natCast_add,Int.natCast_mul,lhi]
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
EXACT_R5_SOURCE_6
printf '%s  %s\n' '4818c8e942dd925f3df2c1087341d73732fe39f3c689cdc143ae5055b7456c7b' 'ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean'|sha256sum -c -

cat > AuditActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean <<'EXACT_R5_SOURCE_7'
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
EXACT_R5_SOURCE_7
printf '%s  %s\n' 'a054a197e3a471b080fdb05971dc29ce076fabae70a27eb09112643b3d3bc9de' 'AuditActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.lean'|sha256sum -c -

cat > ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean <<'EXACT_R5_SOURCE_8'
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
EXACT_R5_SOURCE_8
printf '%s  %s\n' 'af2d877e1d0fafe93a2e003e1f344fa6cecf21a83d7d7a926d166a2b5e384d5b' 'ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean'|sha256sum -c -

cat > AuditActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean <<'EXACT_R5_SOURCE_9'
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
EXACT_R5_SOURCE_9
printf '%s  %s\n' 'a6b03c2a24bc3310ae1a29ee909fa029e8fa43bf863fe587c1db888c7598b1f2' 'AuditActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.lean'|sha256sum -c -

cat > PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.lean <<'EXACT_R5_SOURCE_10'
import PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000

/-- Explicit actual four-way numerical balance on exactly the 440 new original
candidates previously missed by FreeTest48 and Slice/Parity.  The certificate
values are checked in the kernel against the common original owner arrays;
no numerical result or new geometric predicate is trusted. -/
structure FourCertificate where
 a:Nat
 t:Nat
 u:Nat
 m:Nat
 values:List Nat

def FourCertificate.point (q:FourCertificate):Nat×Nat×Nat×Nat :=
 (q.a,q.t,q.u,q.m)

def FourCertificate.valid (q:FourCertificate):Bool:=
 check q.a q.t q.u q.m q.values


end H3PureOriginalZeroDFourFrameAlternativeDec28
EXACT_R5_SOURCE_10
printf '%s  %s\n' 'bf51fa3140b7dfbe20a7df523e4b395900ebbfd5e19065f0c583338fffe53508' 'PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourCertificateExactLiteralDataHeaderDec29.lean <<'EXACT_R5_SOURCE_11'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : Type:=FourCertificate
example (q:FourCertificate):Nat×Nat×Nat×Nat:=FourCertificate.point q
example (q:FourCertificate):Bool:=FourCertificate.valid q
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate.point
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate.valid
EXACT_R5_SOURCE_11
printf '%s  %s\n' 'b2b4c19a2a3eaeebb0e6ab9c5602cd9ffcc46499a53821e0bbbd070653f3a174' 'AuditPureOriginalD0FourCertificateExactLiteralDataHeaderDec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.lean <<'EXACT_R5_SOURCE_12'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk0:List FourCertificate := [
  ⟨25,5,18,17, [29,14,7,14,41,25,18,26,10,3,11,37,21,15,22,6,0,7,33,18,11,18,44,29,22]⟩,
  ⟨25,5,21,24, [15,35,54,74,44,17,10,30,49,69,39,12,5,25,44,64,34,7,0,20,39,59,78,49,22]⟩,
  ⟨25,5,21,25, [15,35,55,75,46,17,10,30,50,70,41,12,5,25,45,65,36,7,0,20,40,60,80,51,22]⟩,
  ⟨25,5,21,26, [16,37,57,78,48,18,11,31,52,73,43,13,5,26,47,68,38,7,0,21,42,63,83,53,23]⟩,
  ⟨25,5,22,27, [11,27,43,59,75,91,55,18,5,21,38,54,70,86,50,13,0,16,32,48,64,80,96,61,24]⟩,
  ⟨25,5,22,28, [11,28,44,61,77,94,58,19,6,22,39,55,72,88,52,14,0,17,33,50,66,83,99,63,25]⟩,
  ⟨25,5,22,29, [12,29,46,63,80,97,60,20,6,23,40,57,74,91,54,14,0,17,34,51,68,85,102,66,26]⟩,
  ⟨25,5,22,30, [12,30,47,65,82,100,62,21,6,24,41,59,76,94,56,15,0,18,35,53,70,88,105,68,27]⟩,
  ⟨25,5,23,31, [6,18,30,42,54,66,78,90,102,114,70,21,0,12,24,36,48,60,72,84,96,108,120,76,27]⟩,
  ⟨25,5,23,32, [6,19,31,43,56,68,80,93,105,117,73,22,0,13,25,37,50,62,74,87,99,111,123,79,28]⟩,
  ⟨25,6,22,17, [8,19,30,42,53,65,33,11,4,15,27,38,49,61,29,8,0,11,23,34,46,57,68,37,15]⟩,
  ⟨25,6,22,18, [8,20,32,44,56,68,35,12,4,16,28,40,52,64,31,8,0,12,24,36,48,60,71,39,16]⟩,
  ⟨25,6,23,19, [4,12,21,29,37,45,54,62,70,78,42,13,0,8,17,25,33,41,50,58,66,74,82,46,17]⟩,
  ⟨25,6,23,20, [4,13,21,30,38,47,56,64,73,81,44,13,0,8,17,26,34,43,51,60,68,77,85,48,18]⟩,
  ⟨25,6,24,21, [0,4,9,13,18,22,26,31,35,40,44,49,53,58,62,66,71,75,80,84,89,93,97,55,18]⟩,
  ⟨25,6,24,22, [0,5,9,14,19,23,28,32,37,42,46,51,55,60,65,69,74,78,83,88,92,97,101,58,20]⟩,
  ⟨25,6,24,23, [0,5,9,14,19,24,28,33,38,43,47,52,57,62,66,71,76,81,85,90,95,100,104,60,20]⟩,
  ⟨26,5,19,17, [28,11,3,10,36,18,11,17,43,25,18,25,7,0,6,32,14,7,14,39,22,14,21,46,29,22]⟩,
  ⟨26,5,19,18, [29,12,4,10,37,20,11,18,45,27,19,26,8,0,7,33,16,8,14,41,24,15,22,48,31,23]⟩,
  ⟨26,5,20,21, [19,45,24,8,11,36,15,0,2,28,53,32,17,19,45,24,8,11,36,15,0,2,28,53,32,17]⟩]

theorem certificateChunk0_valid:certificateChunk0.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk1:List FourCertificate := [
  ⟨26,5,21,24, [18,42,66,39,16,14,37,61,35,11,9,33,56,30,7,4,28,52,25,2,0,23,47,70,44,21]⟩,
  ⟨26,5,22,25, [10,30,49,69,37,8,0,20,39,59,78,47,18,10,30,49,69,37,8,0,20,39,59,78,47,18]⟩,
  ⟨26,5,22,26, [10,30,50,70,39,8,0,20,40,60,80,49,18,10,30,50,70,39,8,0,20,40,60,80,49,18]⟩,
  ⟨26,5,22,27, [11,32,52,73,41,9,0,21,42,63,83,51,19,11,32,52,73,41,9,0,21,42,63,83,51,19]⟩,
  ⟨26,5,23,28, [11,27,43,59,75,91,53,14,0,16,32,48,64,80,96,58,19,5,21,37,53,69,85,101,64,25]⟩,
  ⟨26,5,23,29, [11,27,44,60,77,93,55,14,0,16,33,49,66,82,99,60,20,5,22,38,55,71,88,104,66,25]⟩,
  ⟨26,5,23,30, [11,28,45,62,79,96,57,15,0,17,34,51,68,85,102,63,21,6,23,40,57,74,91,107,68,26]⟩,
  ⟨26,5,23,31, [12,29,47,64,81,99,59,16,0,18,35,52,70,87,105,65,22,6,23,41,58,76,93,110,71,27]⟩,
  ⟨26,5,23,32, [12,30,48,66,84,102,61,16,0,18,36,54,72,90,108,67,22,6,24,42,60,78,96,113,73,28]⟩,
  ⟨26,6,22,17, [8,23,37,52,23,5,0,15,30,45,59,30,12,8,23,37,52,23,5,0,15,30,45,59,30,12]⟩,
  ⟨26,6,23,18, [8,20,31,43,54,66,32,9,0,12,23,35,47,58,70,36,13,4,16,27,39,50,62,73,40,17]⟩,
  ⟨26,6,23,19, [8,20,32,44,56,68,34,9,0,12,24,36,48,60,72,38,13,4,16,28,40,52,64,76,42,17]⟩,
  ⟨26,6,24,20, [0,9,17,25,34,42,50,59,67,75,83,45,14,0,9,17,25,34,42,50,59,67,75,83,45,14]⟩,
  ⟨26,6,24,21, [0,9,18,26,35,43,52,61,69,78,86,47,15,0,9,18,26,35,43,52,61,69,78,86,47,15]⟩,
  ⟨26,6,25,22, [0,4,9,13,18,22,27,31,36,40,44,49,53,58,62,67,71,76,80,85,89,94,98,102,58,19]⟩,
  ⟨26,6,25,23, [0,5,10,14,19,23,28,33,37,42,46,51,56,60,65,70,74,79,83,88,93,97,102,106,61,21]⟩,
  ⟨26,6,25,24, [0,5,9,14,19,24,28,33,38,43,47,52,57,62,67,71,76,81,86,90,95,100,105,109,63,21]⟩,
  ⟨27,5,19,17, [35,19,15,24,9,4,13,42,26,22,31,16,11,21,5,0,10,38,23,18,28,12,8,17,45,30,25]⟩,
  ⟨27,5,20,18, [28,9,0,6,32,13,4,10,36,17,8,13,39,20,11,17,43,24,15,21,47,28,19,25,50,31,22]⟩,
  ⟨27,5,20,19, [29,10,0,6,33,14,4,10,37,18,8,14,41,22,12,18,45,26,16,22,49,30,20,26,52,33,23]⟩]

theorem certificateChunk1_valid:certificateChunk1.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk2:List FourCertificate := [
  ⟨27,5,22,25, [19,42,66,38,12,9,33,57,28,3,0,23,47,71,42,17,14,38,61,33,8,4,28,52,75,47,22]⟩,
  ⟨27,5,23,26, [15,35,54,74,40,9,0,20,40,59,79,45,14,5,25,44,64,84,50,19,10,30,49,69,88,55,24]⟩,
  ⟨27,5,23,27, [15,35,55,75,42,9,0,20,40,60,80,47,14,5,25,45,65,85,52,19,10,30,50,70,90,57,24]⟩,
  ⟨27,5,23,28, [16,36,57,78,44,9,0,21,42,62,83,49,15,5,26,47,68,88,54,20,11,31,52,73,93,59,25]⟩,
  ⟨27,5,23,29, [16,38,59,80,46,10,0,22,43,64,86,51,15,6,27,48,70,91,56,21,11,32,54,75,96,62,26]⟩,
  ⟨27,5,24,30, [0,16,33,49,66,82,98,58,15,0,16,33,49,66,82,98,58,15,0,16,33,49,66,82,98,58,15]⟩,
  ⟨27,5,24,31, [0,17,34,51,68,85,101,60,16,0,17,34,51,68,85,101,60,16,0,17,34,51,68,85,101,60,16]⟩,
  ⟨27,5,24,32, [0,18,35,52,70,87,104,63,17,0,18,35,52,70,87,104,63,17,0,18,35,52,70,87,104,63,17]⟩,
  ⟨27,6,23,17, [11,25,39,54,23,4,0,14,29,43,57,27,8,3,18,32,47,61,30,12,7,21,36,50,64,34,15]⟩,
  ⟨27,6,23,18, [11,26,41,56,25,5,0,15,30,45,60,29,9,4,19,34,49,64,33,13,8,23,38,53,67,36,16]⟩,
  ⟨27,6,24,19, [0,12,24,35,47,59,70,35,10,0,12,24,35,47,59,70,35,10,0,12,24,35,47,59,70,35,10]⟩,
  ⟨27,6,24,20, [0,12,24,36,48,60,72,37,10,0,12,24,36,48,60,72,37,10,0,12,24,36,48,60,72,37,10]⟩,
  ⟨27,6,25,21, [5,13,21,30,38,46,55,63,72,80,88,48,15,0,9,17,26,34,42,51,59,67,76,84,92,52,19]⟩,
  ⟨27,6,25,22, [4,13,22,30,39,48,56,65,74,82,91,50,15,0,9,17,26,35,43,52,61,69,78,87,95,54,20]⟩,
  ⟨27,6,26,23, [0,4,9,13,18,22,27,31,36,40,45,49,54,58,63,67,72,76,81,85,90,94,99,103,107,61,20]⟩,
  ⟨27,6,26,24, [0,5,10,14,19,24,28,33,37,42,47,51,56,61,65,70,74,79,84,88,93,98,102,107,111,64,22]⟩,
  ⟨27,6,26,25, [0,5,9,14,19,24,28,33,38,43,48,52,57,62,67,71,76,81,86,91,95,100,105,110,114,66,22]⟩,
  ⟨27,7,26,17, [0,4,8,11,15,19,22,26,29,33,37,40,44,48,51,55,58,62,66,69,73,77,80,84,87,45,16]⟩,
  ⟨28,5,20,18, [23,6,0,9,37,20,14,23,6,0,9,37,20,14,23,6,0,9,37,20,14,23,6,0,9,37,20,14]⟩,
  ⟨28,5,22,23, [18,44,19,0,1,27,53,28,9,10,36,61,36,17,18,44,19,0,1,27,53,28,9,10,36,61,36,17]⟩]

theorem certificateChunk2_valid:certificateChunk2.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk3:List FourCertificate := [
  ⟨28,5,22,24, [19,46,20,0,1,28,55,29,9,10,37,63,38,18,19,46,20,0,1,28,55,29,9,10,37,63,38,18]⟩,
  ⟨28,5,23,26, [19,42,66,36,9,4,28,52,76,45,18,14,38,61,31,4,0,23,47,71,41,13,9,33,57,80,50,23]⟩,
  ⟨28,5,23,27, [20,44,69,38,10,5,30,54,79,48,20,15,39,64,33,5,0,25,49,74,43,15,10,35,59,83,53,24]⟩,
  ⟨28,5,24,28, [0,20,40,60,80,45,10,0,20,40,60,80,45,10,0,20,40,60,80,45,10,0,20,40,60,80,45,10]⟩,
  ⟨28,5,24,29, [0,20,41,62,82,46,10,0,20,41,62,82,46,10,0,20,41,62,82,46,10,0,20,41,62,82,46,10]⟩,
  ⟨28,5,24,30, [0,22,43,64,85,49,11,0,22,43,64,85,49,11,0,22,43,64,85,49,11,0,22,43,64,85,49,11]⟩,
  ⟨28,5,24,31, [0,22,44,66,87,50,11,0,22,44,66,87,50,11,0,22,44,66,87,50,11,0,22,44,66,87,50,11]⟩,
  ⟨28,5,25,32, [11,28,45,61,78,95,112,69,23,5,22,39,56,73,89,106,63,17,0,17,33,50,67,84,101,117,74,28]⟩,
  ⟨28,6,23,17, [14,31,49,20,5,3,21,38,56,27,12,10,28,45,17,1,0,17,35,52,24,8,7,24,42,59,31,15]⟩,
  ⟨28,6,24,18, [0,15,29,44,58,26,6,0,15,29,44,58,26,6,0,15,29,44,58,26,6,0,15,29,44,58,26,6]⟩,
  ⟨28,6,24,19, [0,15,30,45,60,28,6,0,15,30,45,60,28,6,0,15,30,45,60,28,6,0,15,30,45,60,28,6]⟩,
  ⟨28,6,25,20, [8,20,31,43,55,67,79,41,14,4,16,27,39,51,63,75,37,10,0,12,24,35,47,59,71,82,45,18]⟩,
  ⟨28,6,25,21, [8,20,33,45,57,69,81,44,15,4,16,28,41,53,65,77,40,11,0,12,24,37,49,61,73,85,48,19]⟩,
  ⟨28,6,26,22, [0,8,17,25,33,42,50,59,67,76,84,92,50,15,0,8,17,25,33,42,50,59,67,76,84,92,50,15]⟩,
  ⟨28,6,26,23, [0,8,17,26,34,43,52,61,69,78,87,95,52,16,0,8,17,26,34,43,52,61,69,78,87,95,52,16]⟩,
  ⟨28,6,27,24, [0,4,9,13,18,22,27,31,36,40,45,49,54,58,63,67,72,76,81,85,90,94,99,103,108,112,64,21]⟩,
  ⟨28,6,27,25, [0,5,10,14,19,24,28,33,38,42,47,51,56,61,65,70,75,79,84,89,93,98,103,107,112,116,67,23]⟩,
  ⟨28,6,27,26, [0,5,9,14,19,24,29,33,38,43,48,52,57,62,67,72,76,81,86,91,96,100,105,110,115,119,69,23]⟩,
  ⟨28,7,27,17, [0,4,7,11,14,18,21,25,28,32,35,39,43,46,50,53,57,60,64,67,71,74,78,81,85,88,45,16]⟩,
  ⟨28,7,27,18, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,47,16]⟩]

theorem certificateChunk3_valid:certificateChunk3.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk0_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk1_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk2_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk3_valid
EXACT_R5_SOURCE_12
printf '%s  %s\n' 'da0d97fd67782d948e75c7a7d1a528a004c898ea2220656b2ddd48d4860b3c30' 'PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.lean <<'EXACT_R5_SOURCE_13'
import PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk0.all FourCertificate.valid=true:=certificateChunk0_valid
example : certificateChunk1.all FourCertificate.valid=true:=certificateChunk1_valid
example : certificateChunk2.all FourCertificate.valid=true:=certificateChunk2_valid
example : certificateChunk3.all FourCertificate.valid=true:=certificateChunk3_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk0_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk1_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk2_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk3_valid
EXACT_R5_SOURCE_13
printf '%s  %s\n' '640bae1a58d8d8cd4dc32d0dbd9ce3c897e1656bc48040c7d2cae837de989f64' 'AuditPureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.lean <<'EXACT_R5_SOURCE_14'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk4:List FourCertificate := [
  ⟨29,5,20,18, [39,24,21,32,17,14,25,10,7,18,3,0,11,43,28,24,36,21,17,29,14,10,22,7,3,15,46,31,28]⟩,
  ⟨29,5,21,19, [34,15,8,16,45,26,19,27,8,0,9,38,19,11,20,49,30,22,31,12,4,12,42,23,15,23,52,34,26]⟩,
  ⟨29,5,21,20, [35,16,7,16,46,27,19,27,8,0,8,38,20,11,19,50,31,22,31,12,3,12,42,23,15,23,53,35,26]⟩,
  ⟨29,5,23,24, [22,48,21,0,0,26,52,25,4,4,30,56,30,9,9,35,61,34,13,13,39,65,38,17,17,43,69,43,22]⟩,
  ⟨29,5,23,25, [22,49,22,0,0,27,54,26,4,4,31,58,31,9,9,36,63,35,13,13,40,67,40,18,18,45,71,44,22]⟩,
  ⟨29,5,24,27, [19,43,66,34,5,0,24,47,71,39,10,5,28,52,76,44,15,9,33,57,81,49,19,14,38,62,85,53,24]⟩,
  ⟨29,5,24,28, [20,44,69,36,6,0,25,49,74,41,11,5,30,54,79,46,16,10,35,59,84,51,21,15,40,64,88,56,25]⟩,
  ⟨29,5,25,29, [15,35,55,75,95,58,21,10,30,50,70,90,53,16,5,25,45,65,85,48,11,0,20,40,60,80,100,63,26]⟩,
  ⟨29,5,25,30, [16,36,57,78,98,60,22,10,31,52,72,93,55,17,5,26,47,67,88,50,11,0,21,41,62,83,103,65,27]⟩,
  ⟨29,5,25,31, [16,37,59,80,101,62,23,11,32,53,75,96,57,17,6,27,48,69,91,52,12,0,22,43,64,85,106,68,28]⟩,
  ⟨29,5,25,32, [16,38,59,81,103,64,23,10,32,54,76,98,58,17,5,27,49,70,92,53,12,0,21,43,65,87,108,69,28]⟩,
  ⟨29,6,24,17, [14,31,48,18,2,0,17,34,51,21,5,3,21,38,55,25,9,7,24,41,58,28,12,10,27,44,61,32,16]⟩,
  ⟨29,6,24,18, [14,32,49,19,2,0,17,35,53,23,5,3,21,39,56,26,9,7,24,42,60,30,12,10,28,46,63,33,16]⟩,
  ⟨29,6,25,19, [11,26,40,55,70,36,13,7,22,37,51,66,32,10,3,18,33,48,62,28,6,0,14,29,44,59,73,39,17]⟩,
  ⟨29,6,25,20, [11,27,42,57,73,38,14,8,23,38,54,69,34,10,4,19,34,50,65,30,7,0,15,31,46,61,76,42,18]⟩,
  ⟨29,6,26,21, [8,20,32,44,56,68,80,40,11,0,12,24,36,48,60,72,84,44,15,4,16,28,40,52,64,76,87,48,19]⟩,
  ⟨29,6,26,22, [8,21,33,45,58,70,82,43,12,0,13,25,37,49,62,74,86,47,16,4,17,29,41,54,66,78,90,51,20]⟩,
  ⟨29,6,27,23, [4,12,21,29,38,46,55,63,72,80,89,97,53,16,0,8,17,25,34,42,51,59,68,76,85,93,101,57,20]⟩,
  ⟨29,6,27,24, [5,14,22,31,40,49,57,66,75,84,92,101,56,18,0,9,18,27,35,44,53,62,70,79,88,97,105,60,22]⟩,
  ⟨29,6,28,26, [0,5,10,14,19,24,28,33,38,42,47,52,56,61,66,70,75,80,84,89,94,98,103,108,112,117,121,70,24]⟩]

theorem certificateChunk4_valid:certificateChunk4.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk5:List FourCertificate := [
  ⟨29,6,28,27, [0,5,9,14,19,24,29,33,38,43,48,53,57,62,67,72,77,81,86,91,96,101,105,110,115,120,124,72,24]⟩,
  ⟨29,7,27,17, [3,10,17,24,31,38,45,51,58,65,72,79,38,12,0,7,14,20,27,34,41,48,55,62,69,76,82,41,15]⟩,
  ⟨29,7,28,18, [0,4,7,11,15,18,22,25,29,33,36,40,43,47,50,54,58,61,65,68,72,76,79,83,86,90,93,48,17]⟩,
  ⟨30,5,21,19, [33,16,11,22,5,0,11,43,27,22,33,16,11,22,5,0,11,43,27,22,33,16,11,22,5,0,11,43,27,22]⟩,
  ⟨30,5,22,20, [30,10,0,8,38,17,8,15,45,25,15,23,52,32,23,30,10,0,8,38,17,8,15,45,25,15,23,52,32,23]⟩,
  ⟨30,5,22,21, [30,10,0,7,38,18,7,15,46,25,15,23,53,33,23,30,10,0,7,38,18,7,15,46,25,15,23,53,33,23]⟩,
  ⟨30,5,23,24, [29,59,35,17,21,51,26,9,12,42,18,0,4,34,63,39,22,25,55,30,13,17,46,22,5,8,38,67,43,26]⟩,
  ⟨30,5,25,28, [0,24,48,71,37,6,0,24,48,71,37,6,0,24,48,71,37,6,0,24,48,71,37,6,0,24,48,71,37,6]⟩,
  ⟨30,5,25,29, [0,24,49,73,39,6,0,24,49,73,39,6,0,24,49,73,39,6,0,24,49,73,39,6,0,24,49,73,39,6]⟩,
  ⟨30,5,25,30, [0,25,50,75,41,7,0,25,50,75,41,7,0,25,50,75,41,7,0,25,50,75,41,7,0,25,50,75,41,7]⟩,
  ⟨30,5,26,31, [10,31,52,72,93,53,12,0,21,41,62,83,103,63,23,10,31,52,72,93,53,12,0,21,41,62,83,103,63,23]⟩,
  ⟨30,5,26,32, [11,32,53,75,96,55,13,0,22,43,64,85,106,66,24,11,32,53,75,96,55,13,0,22,43,64,85,106,66,24]⟩,
  ⟨30,6,24,17, [1,21,41,13,0,1,21,41,13,0,1,21,41,13,0,1,21,41,13,0,1,21,41,13,0,1,21,41,13,0]⟩,
  ⟨30,6,25,18, [0,18,35,52,21,3,0,18,35,52,21,3,0,18,35,52,21,3,0,18,35,52,21,3,0,18,35,52,21,3]⟩,
  ⟨30,6,25,19, [0,18,36,54,22,3,0,18,36,54,22,3,0,18,36,54,22,3,0,18,36,54,22,3,0,18,36,54,22,3]⟩,
  ⟨30,6,26,20, [7,22,37,52,67,31,7,0,15,30,45,60,74,38,14,7,22,37,52,67,31,7,0,15,30,45,60,74,38,14]⟩,
  ⟨30,6,26,21, [8,23,39,54,70,33,8,0,16,31,47,62,77,41,15,8,23,39,54,70,33,8,0,16,31,47,62,77,41,15]⟩,
  ⟨30,6,27,22, [0,12,24,36,48,60,72,84,43,12,0,12,24,36,48,60,72,84,43,12,0,12,24,36,48,60,72,84,43,12]⟩,
  ⟨30,6,27,23, [0,12,24,37,49,62,74,86,45,12,0,12,24,37,49,62,74,86,45,12,0,12,24,37,49,62,74,86,45,12]⟩,
  ⟨30,6,28,24, [0,9,17,26,34,43,51,60,68,77,85,94,102,56,18,0,9,17,26,34,43,51,60,68,77,85,94,102,56,18]⟩]

theorem certificateChunk5_valid:certificateChunk5.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk6:List FourCertificate := [
  ⟨30,6,28,25, [0,9,17,26,35,44,53,61,70,79,88,97,105,58,18,0,9,17,26,35,44,53,61,70,79,88,97,105,58,18]⟩,
  ⟨30,6,29,26, [0,5,9,14,18,23,27,32,36,41,45,50,54,59,64,68,73,77,82,86,91,95,100,104,109,113,118,122,70,24]⟩,
  ⟨30,6,29,27, [0,5,10,14,19,24,28,33,38,42,47,52,56,61,66,70,75,80,84,89,94,98,103,108,112,117,122,126,73,25]⟩,
  ⟨30,6,29,28, [0,5,9,14,19,24,29,33,38,43,48,53,57,62,67,72,77,81,86,91,96,101,105,110,115,120,125,129,75,25]⟩,
  ⟨30,7,28,17, [0,6,13,20,27,33,40,47,54,60,67,74,80,38,12,0,6,13,20,27,33,40,47,54,60,67,74,80,38,12]⟩,
  ⟨30,7,29,19, [0,4,8,11,15,19,22,26,29,33,37,40,44,48,51,55,59,62,66,69,73,77,80,84,88,91,95,98,51,18]⟩,
  ⟨31,5,22,19, [39,20,14,25,6,0,11,42,23,18,28,9,4,14,46,27,21,32,13,7,18,49,30,25,35,16,11,21,52,34,28]⟩,
  ⟨31,5,22,20, [39,21,14,25,6,0,10,43,24,18,28,10,3,14,46,28,21,32,13,7,17,50,31,25,35,17,10,21,53,35,29]⟩,
  ⟨31,5,23,21, [33,11,0,7,37,15,4,11,41,19,8,15,45,22,11,18,48,26,15,22,52,30,19,26,56,34,23,30,59,37,26]⟩,
  ⟨31,5,23,23, [35,13,0,7,39,17,4,11,43,21,8,15,47,25,12,19,51,29,16,23,55,33,20,27,59,37,24,31,63,41,28]⟩,
  ⟨31,5,24,25, [28,58,32,12,15,45,19,0,2,32,62,36,17,19,49,23,4,7,36,66,40,21,24,53,27,8,11,41,70,44,25]⟩,
  ⟨31,5,26,29, [19,43,67,91,55,21,14,38,62,86,50,17,10,33,57,81,45,12,5,29,53,76,40,7,0,24,48,72,95,59,26]⟩,
  ⟨31,5,26,30, [20,45,69,94,57,23,15,40,64,89,52,18,10,35,59,84,47,13,5,30,54,79,42,8,0,25,49,74,98,62,28]⟩,
  ⟨31,5,26,31, [20,45,70,95,59,23,15,40,65,90,54,18,10,35,60,85,49,13,5,30,55,80,44,8,0,25,50,75,100,64,28]⟩,
  ⟨31,5,26,32, [21,47,73,98,61,24,16,42,67,93,56,19,11,36,62,88,51,14,5,31,57,83,46,8,0,26,52,78,103,66,29]⟩,
  ⟨31,6,24,17, [23,46,20,9,13,36,10,0,3,26,49,23,13,16,39,13,3,7,29,52,26,16,20,42,16,6,10,33,55,29,19]⟩,
  ⟨31,6,25,18, [17,38,58,28,14,14,34,55,25,10,11,31,51,22,7,7,28,48,18,4,4,24,45,15,0,1,21,41,61,32,17]⟩,
  ⟨31,6,26,19, [14,32,49,67,34,14,11,28,46,63,30,11,7,25,42,60,27,7,4,21,39,56,23,4,0,18,35,53,70,37,18]⟩,
  ⟨31,6,26,20, [14,32,51,69,35,14,11,29,47,65,31,11,7,25,43,62,28,7,3,21,40,58,24,3,0,18,36,54,72,39,18]⟩,
  ⟨31,6,27,21, [12,27,42,57,72,34,8,0,16,31,46,61,76,38,12,4,19,34,50,65,80,42,16,8,23,38,53,68,83,46,20]⟩]

theorem certificateChunk6_valid:certificateChunk6.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk7:List FourCertificate := [
  ⟨31,6,27,22, [11,27,43,58,74,35,8,0,15,31,46,62,78,39,12,4,19,35,50,66,82,43,16,7,23,39,54,70,85,47,20]⟩,
  ⟨31,6,28,23, [8,20,32,44,56,68,80,92,50,17,4,16,28,40,52,64,76,88,46,13,0,12,24,36,48,60,72,84,96,54,21]⟩,
  ⟨31,6,28,24, [8,20,33,45,58,70,83,95,52,17,4,16,29,41,54,66,79,91,48,13,0,12,25,37,50,62,75,87,99,56,21]⟩,
  ⟨31,6,29,25, [4,13,21,30,39,47,56,64,73,81,90,99,107,59,18,0,9,17,26,34,43,51,60,69,77,86,94,103,111,63,23]⟩,
  ⟨31,6,29,26, [4,13,22,31,39,48,57,66,75,84,92,101,110,61,19,0,8,17,26,35,44,53,61,70,79,88,97,106,114,65,23]⟩,
  ⟨31,6,30,27, [0,5,9,14,18,23,27,32,37,41,46,50,55,59,64,68,73,77,82,87,91,96,100,105,109,114,118,123,127,73,25]⟩,
  ⟨31,6,30,28, [0,4,9,14,18,23,28,32,37,42,46,51,56,60,65,70,74,79,84,88,93,98,102,107,112,116,121,126,130,75,25]⟩,
  ⟨31,6,30,29, [0,5,10,14,19,24,29,34,38,43,48,53,58,62,67,72,77,82,86,91,96,101,106,110,115,120,125,130,134,78,26]⟩,
  ⟨31,7,28,17, [6,16,26,36,46,55,65,75,35,12,3,13,23,32,42,52,62,72,32,9,0,9,19,29,39,49,59,69,78,38,15]⟩,
  ⟨31,7,29,18, [3,10,17,24,30,37,44,51,58,65,71,78,85,41,13,0,6,13,20,27,34,41,47,54,61,68,75,82,88,44,16]⟩,
  ⟨31,7,30,19, [0,4,7,11,14,18,21,25,29,32,36,39,43,46,50,53,57,60,64,68,71,75,78,82,85,89,92,96,99,51,18]⟩,
  ⟨31,7,30,20, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,53,18]⟩,
  ⟨32,5,23,21, [39,19,11,21,54,34,26,36,15,7,17,50,30,22,32,12,4,14,47,26,18,28,8,0,10,43,23,15,25,57,37,29]⟩,
  ⟨32,5,25,27, [28,59,31,9,10,41,72,44,22,24,54,26,4,6,37,68,40,17,19,50,22,0,2,32,63,35,13,15,46,76,48,26]⟩,
  ⟨32,5,26,30, [20,48,77,44,13,10,39,67,34,4,0,29,58,86,53,23,20,48,77,44,13,10,39,67,34,4,0,29,58,86,53,23]⟩,
  ⟨32,5,27,31, [20,45,69,94,55,19,10,35,59,84,45,9,0,25,50,74,99,60,24,15,40,64,89,50,14,5,30,54,79,103,65,29]⟩,
  ⟨32,5,27,32, [20,45,70,95,57,19,10,35,60,85,47,9,0,25,50,75,100,62,24,15,40,65,90,52,14,5,30,55,80,105,67,29]⟩,
  ⟨32,6,26,19, [13,34,55,23,7,6,27,48,16,0,0,20,41,61,30,14,13,34,55,23,7,6,27,48,16,0,0,20,41,61,30,14]⟩,
  ⟨32,6,27,20, [14,32,50,67,32,11,7,25,42,60,25,4,0,17,35,53,71,36,15,10,28,46,64,29,7,3,21,39,57,74,39,18]⟩,
  ⟨32,6,27,21, [15,33,52,70,35,12,7,26,44,63,27,5,0,18,37,55,74,38,16,11,30,48,66,31,8,4,22,41,59,77,42,19]⟩]

theorem certificateChunk7_valid:certificateChunk7.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk4_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk5_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk6_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk7_valid
EXACT_R5_SOURCE_14
printf '%s  %s\n' 'da2c5a3f9f5f6776888532d5df4655ec57fb8e7039c18a949ffa47d517df6325' 'PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.lean <<'EXACT_R5_SOURCE_15'
import PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk4.all FourCertificate.valid=true:=certificateChunk4_valid
example : certificateChunk5.all FourCertificate.valid=true:=certificateChunk5_valid
example : certificateChunk6.all FourCertificate.valid=true:=certificateChunk6_valid
example : certificateChunk7.all FourCertificate.valid=true:=certificateChunk7_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk4_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk5_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk6_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk7_valid
EXACT_R5_SOURCE_15
printf '%s  %s\n' '692f3d0cf20f6f1027fda6140bf963f052b40a5da47551d0c5c9f65fe9f28459' 'AuditPureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.lean <<'EXACT_R5_SOURCE_16'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk8:List FourCertificate := [
  ⟨32,6,28,22, [0,15,31,46,61,76,37,9,0,15,31,46,61,76,37,9,0,15,31,46,61,76,37,9,0,15,31,46,61,76,37,9]⟩,
  ⟨32,6,28,23, [0,15,31,47,63,78,38,9,0,15,31,47,63,78,38,9,0,15,31,47,63,78,38,9,0,15,31,47,63,78,38,9]⟩,
  ⟨32,6,29,24, [8,20,32,45,57,69,81,93,49,14,0,12,24,36,49,61,73,85,97,53,18,4,16,28,41,53,65,77,89,101,57,22]⟩,
  ⟨32,6,29,25, [8,21,33,46,58,71,84,96,51,14,0,12,25,37,50,63,75,88,100,55,18,4,17,29,42,54,67,79,92,104,59,23]⟩,
  ⟨32,6,30,26, [0,9,18,26,35,43,52,61,69,78,87,95,104,112,62,20,0,9,18,26,35,43,52,61,69,78,87,95,104,112,62,20]⟩,
  ⟨32,6,30,27, [0,9,18,27,36,44,53,62,71,80,89,98,107,115,64,20,0,9,18,27,36,44,53,62,71,80,89,98,107,115,64,20]⟩,
  ⟨32,6,31,28, [0,5,9,14,18,23,28,32,37,41,46,50,55,59,64,69,73,78,82,87,91,96,101,105,110,114,119,123,128,132,76,26]⟩,
  ⟨32,6,31,29, [0,4,9,14,18,23,28,32,37,42,46,51,56,60,65,70,75,79,84,89,93,98,103,107,112,117,121,126,131,135,78,26]⟩,
  ⟨32,6,31,30, [0,5,10,14,19,24,29,34,38,43,48,53,58,62,67,72,77,82,87,91,96,101,106,111,115,120,125,130,135,139,81,27]⟩,
  ⟨32,7,29,17, [6,16,26,35,45,55,64,74,33,9,0,10,19,29,39,48,58,68,77,36,13,3,13,23,32,42,52,61,71,80,39,16]⟩,
  ⟨32,7,30,18, [0,6,13,20,26,33,40,46,53,60,66,73,80,86,41,13,0,6,13,20,26,33,40,46,53,60,66,73,80,86,41,13]⟩,
  ⟨32,7,30,19, [0,7,14,21,28,35,42,49,56,63,70,77,84,90,44,14,0,7,14,21,28,35,42,49,56,63,70,77,84,90,44,14]⟩,
  ⟨32,7,31,20, [0,4,7,11,15,18,22,25,29,33,36,40,43,47,51,54,58,61,65,69,72,76,79,83,87,90,94,97,101,104,54,19]⟩,
  ⟨33,5,23,20, [44,26,21,34,15,11,23,5,0,13,48,29,25,37,19,14,27,8,4,16,51,33,28,41,22,18,30,12,7,20,54,36,32]⟩,
  ⟨33,5,23,21, [45,27,21,34,16,11,23,5,0,13,48,30,25,38,19,14,27,9,3,16,52,34,28,41,23,18,30,12,7,20,55,37,32]⟩,
  ⟨33,5,24,22, [31,10,0,9,42,21,11,20,53,32,22,31,10,0,9,42,21,11,20,53,32,22,31,10,0,9,42,21,11,20,53,32,22]⟩,
  ⟨33,5,24,23, [33,11,0,10,44,22,12,21,55,34,23,33,11,0,10,44,22,12,21,55,34,23,33,11,0,10,44,22,12,21,55,34,23]⟩,
  ⟨33,5,26,27, [27,57,27,4,5,35,66,36,13,14,44,74,44,21,23,53,23,0,1,31,61,31,9,10,40,70,40,17,18,48,78,49,26]⟩,
  ⟨33,5,26,28, [27,58,28,4,5,36,67,37,13,14,45,76,46,22,23,54,24,0,1,32,63,33,9,10,41,72,42,18,19,50,80,50,26]⟩,
  ⟨33,5,27,31, [15,43,72,37,5,0,29,58,86,51,19,15,43,72,37,5,0,29,58,86,51,19,15,43,72,37,5,0,29,58,86,51,19]⟩]

theorem certificateChunk8_valid:certificateChunk8.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk9:List FourCertificate := [
  ⟨33,5,28,32, [20,45,69,94,53,15,5,30,54,79,104,63,25,15,40,64,89,48,10,0,25,50,74,99,58,20,10,35,59,84,108,68,30]⟩,
  ⟨33,6,26,18, [23,45,16,4,6,29,52,22,10,13,36,58,29,17,19,42,13,0,3,26,49,19,7,10,32,55,26,13,16,39,61,32,20]⟩,
  ⟨33,6,27,19, [10,30,50,18,1,0,20,40,60,28,11,10,30,50,18,1,0,20,40,60,28,11,10,30,50,18,1,0,20,40,60,28,11]⟩,
  ⟨33,6,27,20, [10,31,52,19,1,0,21,42,62,29,11,10,31,52,19,1,0,21,42,62,29,11,10,31,52,19,1,0,21,42,62,29,11]⟩,
  ⟨33,6,28,21, [15,33,51,69,32,9,4,22,40,58,76,39,16,11,29,47,65,28,5,0,18,36,54,72,35,12,7,25,43,61,79,43,20]⟩,
  ⟨33,6,28,22, [15,34,53,71,34,10,4,23,41,60,79,41,17,12,30,49,68,30,6,0,19,38,56,75,38,13,8,27,45,64,82,45,21]⟩,
  ⟨33,6,29,23, [12,27,42,58,73,89,47,17,8,23,39,54,69,85,43,14,4,19,35,50,66,81,39,10,0,16,31,46,62,77,92,51,21]⟩,
  ⟨33,6,29,24, [12,28,44,60,76,92,49,18,8,24,40,56,72,88,45,14,4,20,36,52,68,84,41,10,0,16,32,48,64,80,95,53,22]⟩,
  ⟨33,6,30,25, [0,13,25,37,49,62,74,86,98,52,15,0,13,25,37,49,62,74,86,98,52,15,0,13,25,37,49,62,74,86,98,52,15]⟩,
  ⟨33,6,30,26, [0,13,26,38,51,64,76,89,101,54,16,0,13,26,38,51,64,76,89,101,54,16,0,13,26,38,51,64,76,89,101,54,16]⟩,
  ⟨33,6,31,27, [4,13,22,30,39,48,56,65,74,82,91,100,108,117,65,20,0,9,17,26,35,43,52,61,69,78,87,95,104,113,121,69,25]⟩,
  ⟨33,6,31,28, [4,13,22,31,40,49,58,67,75,84,93,102,111,120,67,21,0,9,18,26,35,44,53,62,71,80,89,98,107,116,124,71,25]⟩,
  ⟨33,6,32,29, [0,5,9,14,19,23,28,32,37,41,46,51,55,60,64,69,73,78,83,87,92,96,101,105,110,115,119,124,128,133,137,79,27]⟩,
  ⟨33,6,32,30, [0,4,9,14,18,23,28,32,37,42,47,51,56,61,65,70,75,79,84,89,94,98,103,108,112,117,122,126,131,136,140,81,27]⟩,
  ⟨33,6,32,31, [0,5,10,14,19,24,29,34,38,43,48,53,58,63,67,72,77,82,87,91,96,101,106,111,116,120,125,130,135,140,144,84,28]⟩,
  ⟨33,7,29,17, [9,22,35,47,60,72,33,13,6,19,31,44,57,69,30,9,3,16,28,41,53,66,27,6,0,12,25,38,50,63,75,36,16]⟩,
  ⟨33,7,30,18, [0,10,20,29,39,49,59,69,78,35,10,0,10,20,29,39,49,59,69,78,35,10,0,10,20,29,39,49,59,69,78,35,10]⟩,
  ⟨33,7,31,19, [4,11,17,24,31,38,45,51,58,65,72,79,85,92,45,15,0,7,14,21,28,34,41,48,55,62,68,75,82,89,95,48,18]⟩,
  ⟨33,7,32,20, [0,4,7,11,14,18,21,25,28,32,35,39,42,46,49,53,56,60,63,67,70,74,77,81,84,88,91,95,98,102,105,54,19]⟩,
  ⟨33,7,32,21, [0,4,8,11,15,19,22,26,29,33,37,40,44,48,51,55,59,62,66,69,73,77,80,84,88,91,95,99,102,106,109,57,20]⟩]

theorem certificateChunk9_valid:certificateChunk9.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk10:List FourCertificate := [
  ⟨34,5,23,20, [49,32,31,46,29,27,42,26,24,39,22,20,36,19,17,32,15,14,29,12,10,25,9,7,22,5,3,19,2,0,15,52,36,34]⟩,
  ⟨34,5,24,21, [40,20,14,26,6,0,12,47,27,21,33,13,7,19,54,34,28,40,20,14,26,6,0,12,47,27,21,33,13,7,19,54,34,28]⟩,
  ⟨34,5,24,22, [41,21,14,27,7,0,12,48,28,22,34,14,7,19,55,36,29,41,21,14,27,7,0,12,48,28,22,34,14,7,19,55,36,29]⟩,
  ⟨34,5,25,23, [38,15,4,12,46,22,11,20,53,30,19,27,61,37,26,35,11,0,8,42,19,7,16,50,26,15,23,57,34,22,31,64,41,30]⟩,
  ⟨34,5,25,24, [40,16,4,13,47,24,12,20,55,32,19,28,63,39,27,36,12,0,9,43,20,8,16,51,28,15,24,59,35,23,32,66,43,31]⟩,
  ⟨34,5,26,27, [29,63,36,16,21,55,27,8,13,46,19,0,4,38,71,44,25,29,63,36,16,21,55,27,8,13,46,19,0,4,38,71,44,25]⟩,
  ⟨34,5,27,28, [26,57,25,0,0,31,61,29,4,5,35,65,33,9,9,39,70,38,13,13,44,74,42,17,18,48,78,46,22,22,52,82,51,26]⟩,
  ⟨34,5,27,29, [27,58,26,0,0,31,62,30,4,5,36,67,35,9,9,40,71,39,13,13,45,76,44,18,18,49,80,48,22,22,53,84,53,27]⟩,
  ⟨34,5,27,30, [27,59,27,0,0,32,64,32,5,4,36,68,36,9,9,41,73,41,14,14,45,77,45,18,18,50,82,50,23,23,55,86,54,27]⟩,
  ⟨34,5,28,32, [19,48,76,39,5,0,28,57,86,49,14,9,38,67,95,58,24,19,48,76,39,5,0,28,57,86,49,14,9,38,67,95,58,24]⟩,
  ⟨34,6,26,18, [25,50,23,13,18,44,16,7,12,37,10,0,6,31,56,29,19,25,50,23,13,18,44,16,7,12,37,10,0,6,31,56,29,19]⟩,
  ⟨34,6,27,19, [22,45,14,0,2,25,48,17,3,5,28,51,20,6,8,32,55,24,10,12,35,58,27,13,15,38,61,30,16,18,41,64,34,20]⟩,
  ⟨34,6,28,21, [14,35,56,22,2,0,21,42,63,29,9,7,28,49,70,36,16,14,35,56,22,2,0,21,42,63,29,9,7,28,49,70,36,16]⟩,
  ⟨34,6,29,22, [14,32,51,69,30,5,0,18,36,54,73,34,9,3,21,40,58,76,37,13,7,25,43,62,80,41,16,11,29,47,65,83,45,20]⟩,
  ⟨34,6,29,23, [15,34,53,71,32,6,0,19,38,56,75,36,10,4,22,41,60,79,40,14,7,26,45,64,83,44,17,11,30,49,68,86,47,21]⟩,
  ⟨34,6,30,24, [8,24,39,55,70,86,42,11,0,16,31,47,62,78,93,50,19,8,24,39,55,70,86,42,11,0,16,31,47,62,78,93,50,19]⟩,
  ⟨34,6,31,26, [9,21,33,46,58,70,83,95,107,59,20,4,17,29,41,54,66,79,91,103,55,16,0,13,25,37,50,62,74,87,99,111,63,24]⟩,
  ⟨34,6,31,27, [9,21,34,47,59,72,85,98,110,61,21,4,17,30,42,55,68,81,93,106,57,16,0,13,26,38,51,64,76,89,102,114,65,25]⟩,
  ⟨34,6,32,28, [0,8,17,26,34,43,52,61,69,78,87,95,104,113,121,67,21,0,8,17,26,34,43,52,61,69,78,87,95,104,113,121,67,21]⟩,
  ⟨34,6,32,29, [0,9,18,27,36,45,54,63,72,81,90,99,108,117,125,70,22,0,9,18,27,36,45,54,63,72,81,90,99,108,117,125,70,22]⟩]

theorem certificateChunk10_valid:certificateChunk10.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk11:List FourCertificate := [
  ⟨34,6,33,30, [0,5,9,14,19,23,28,32,37,42,46,51,55,60,64,69,74,78,83,87,92,97,101,106,110,115,120,124,129,133,138,142,82,28]⟩,
  ⟨34,6,33,31, [0,4,9,14,18,23,28,33,37,42,47,51,56,61,65,70,75,80,84,89,94,98,103,108,113,117,122,127,131,136,141,145,84,28]⟩,
  ⟨34,6,33,32, [0,5,10,14,19,24,29,34,39,43,48,53,58,63,67,72,77,82,87,92,96,101,106,111,116,121,125,130,135,140,145,149,87,29]⟩,
  ⟨34,7,30,17, [7,19,31,44,56,68,28,7,0,13,25,37,50,62,74,34,13,7,19,31,44,56,68,28,7,0,13,25,37,50,62,74,34,13]⟩,
  ⟨34,7,30,18, [6,19,32,44,57,70,29,7,0,12,25,38,51,64,76,35,13,6,19,32,44,57,70,29,7,0,12,25,38,51,64,76,35,13]⟩,
  ⟨34,7,31,19, [6,16,26,36,46,56,66,76,86,41,14,3,13,23,33,43,53,63,73,83,38,11,0,10,20,30,40,50,60,70,80,89,44,17]⟩,
  ⟨34,7,33,21, [0,4,7,11,14,18,22,25,29,32,36,39,43,46,50,54,57,61,64,68,71,75,78,82,86,89,93,96,100,103,107,110,57,20]⟩,
  ⟨34,7,33,22, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,106,110,113,59,20]⟩,
  ⟨35,5,23,19, [0,1,18,3,4,22,6,7,25,9,11,28,12,14,31,16,17,34,19,20,38,22,23,41,25,27,44,28,30,47,32,33,50,35,36]⟩,
  ⟨35,5,24,21, [49,30,27,42,23,20,35,17,13,28,10,6,21,3,0,14,52,34,30,45,27,24,38,20,17,31,13,10,25,6,3,18,55,37,34]⟩,
  ⟨35,5,25,23, [30,9,0,12,48,27,19,30,9,0,12,48,27,19,30,9,0,12,48,27,19,30,9,0,12,48,27,19,30,9,0,12,48,27,19]⟩,
  ⟨35,5,26,25, [39,14,0,8,43,18,4,12,47,22,8,16,51,26,12,20,55,30,16,24,59,34,20,28,63,38,24,32,67,42,28,36,70,45,31]⟩,
  ⟨35,5,26,26, [40,15,0,8,44,19,4,12,48,23,8,16,52,27,12,20,56,31,16,24,60,35,20,28,64,39,24,32,68,43,28,36,72,47,32]⟩,
  ⟨35,5,27,28, [33,67,38,16,20,54,25,4,8,41,75,46,25,29,63,33,12,16,50,21,0,3,37,71,42,21,25,58,29,8,12,46,79,50,29]⟩,
  ⟨35,6,27,19, [27,53,24,12,17,43,14,3,8,33,59,30,19,24,50,20,9,14,40,11,0,4,30,56,27,16,21,46,17,6,11,37,62,33,22]⟩,
  ⟨35,6,28,20, [2,25,48,16,0,2,25,48,16,0,2,25,48,16,0,2,25,48,16,0,2,25,48,16,0,2,25,48,16,0,2,25,48,16,0]⟩,
  ⟨35,6,29,21, [18,38,59,23,3,0,21,42,63,26,6,4,25,45,66,30,10,7,28,49,70,33,13,11,32,52,73,37,17,14,35,56,76,40,20]⟩,
  ⟨35,6,29,22, [18,39,61,24,2,0,21,43,64,28,6,3,25,46,68,31,10,7,28,50,71,35,13,11,32,53,75,38,17,14,36,57,78,42,20]⟩,
  ⟨35,6,30,23, [0,18,37,55,73,33,6,0,18,37,55,73,33,6,0,18,37,55,73,33,6,0,18,37,55,73,33,6,0,18,37,55,73,33,6]⟩,
  ⟨35,6,31,25, [11,27,43,58,74,90,44,11,0,15,31,47,62,78,94,48,15,4,19,35,51,66,82,98,52,19,8,23,39,55,70,86,101,56,23]⟩]

theorem certificateChunk11_valid:certificateChunk11.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk8_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk9_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk10_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk11_valid
EXACT_R5_SOURCE_16
printf '%s  %s\n' '761c7f51b905105ad229357880b8706ba5ca43e9cda458c121fda2c8006e1fd9' 'PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.lean <<'EXACT_R5_SOURCE_17'
import PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk8.all FourCertificate.valid=true:=certificateChunk8_valid
example : certificateChunk9.all FourCertificate.valid=true:=certificateChunk9_valid
example : certificateChunk10.all FourCertificate.valid=true:=certificateChunk10_valid
example : certificateChunk11.all FourCertificate.valid=true:=certificateChunk11_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk8_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk9_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk10_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk11_valid
EXACT_R5_SOURCE_17
printf '%s  %s\n' 'a8fb1d8719367ddebc1bed03fe13c4df7d1fb7ba0215eaca0e3b57e9e355fc4f' 'AuditPureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.lean <<'EXACT_R5_SOURCE_18'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk12:List FourCertificate := [
  ⟨35,6,32,26, [8,20,32,44,56,68,80,92,104,55,16,0,12,24,36,48,60,72,84,96,108,59,20,4,16,28,40,52,64,76,88,100,112,63,24]⟩,
  ⟨35,6,32,27, [9,21,34,46,58,71,83,96,108,58,17,0,13,25,38,50,63,75,87,100,112,62,21,5,17,29,42,54,67,79,92,104,116,66,25]⟩,
  ⟨35,6,32,28, [9,22,34,47,60,73,85,98,111,60,18,0,13,26,39,51,64,77,90,102,115,64,22,5,17,30,43,56,68,81,94,107,119,68,26]⟩,
  ⟨35,6,33,29, [5,13,22,31,40,48,57,66,75,83,92,101,110,118,127,71,23,0,9,18,27,35,44,53,62,70,79,88,97,105,114,123,131,75,27]⟩,
  ⟨35,6,33,30, [4,13,22,31,40,49,58,67,76,85,94,103,112,121,130,73,23,0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,134,77,27]⟩,
  ⟨35,6,34,32, [0,4,9,14,18,23,28,33,37,42,47,51,56,61,66,70,75,80,84,89,94,99,103,108,113,117,122,127,132,136,141,146,150,87,29]⟩,
  ⟨35,7,31,18, [9,22,34,47,59,72,30,7,0,12,25,37,50,63,75,33,10,3,15,28,41,53,66,78,36,13,6,19,31,44,56,69,81,39,17]⟩,
  ⟨35,7,32,19, [7,17,26,36,46,56,65,75,85,39,12,0,10,20,30,39,49,59,69,78,88,42,15,4,13,23,33,43,52,62,72,82,91,45,18]⟩,
  ⟨35,7,33,20, [4,10,17,24,31,37,44,51,58,64,71,78,85,91,98,48,16,0,7,14,21,27,34,41,48,54,61,68,75,81,88,95,101,51,19]⟩,
  ⟨35,7,33,21, [3,10,17,24,31,38,45,52,59,66,73,80,87,94,101,50,16,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,104,53,19]⟩,
  ⟨35,7,34,22, [0,4,7,11,15,18,22,25,29,33,36,40,43,47,51,54,58,61,65,69,72,76,79,83,87,90,94,97,101,105,108,112,115,60,21]⟩,
  ⟨36,5,25,22, [49,29,24,39,19,14,28,8,4,18,56,36,31,46,26,21,35,15,11,25,5,0,14,53,33,28,42,22,18,32,12,7,21,59,40,35]⟩,
  ⟨36,5,26,24, [40,17,7,18,55,32,22,33,10,0,11,48,25,15,26,62,39,29,40,17,7,18,55,32,22,33,10,0,11,48,25,15,26,62,39,29]⟩,
  ⟨36,5,28,30, [20,55,24,0,3,38,72,41,17,20,55,24,0,3,38,72,41,17,20,55,24,0,3,38,72,41,17,20,55,24,0,3,38,72,41,17]⟩,
  ⟨36,6,29,21, [21,44,68,34,17,17,41,65,30,13,14,38,61,27,10,10,34,58,24,6,7,31,55,20,3,4,27,51,17,0,0,24,48,71,37,20]⟩,
  ⟨36,6,30,22, [0,21,42,63,25,3,0,21,42,63,25,3,0,21,42,63,25,3,0,21,42,63,25,3,0,21,42,63,25,3,0,21,42,63,25,3]⟩,
  ⟨36,6,30,23, [0,22,44,65,27,4,0,22,44,65,27,4,0,22,44,65,27,4,0,22,44,65,27,4,0,22,44,65,27,4,0,22,44,65,27,4]⟩,
  ⟨36,6,31,24, [15,34,53,71,90,47,19,12,30,49,67,86,44,15,8,26,45,64,82,40,12,4,23,41,60,79,36,8,0,19,38,56,75,93,51,23]⟩,
  ⟨36,6,32,25, [0,16,31,46,62,77,92,46,12,0,16,31,46,62,77,92,46,12,0,16,31,46,62,77,92,46,12,0,16,31,46,62,77,92,46,12]⟩,
  ⟨36,6,32,26, [0,16,31,47,63,79,94,47,12,0,16,31,47,63,79,94,47,12,0,16,31,47,63,79,94,47,12,0,16,31,47,63,79,94,47,12]⟩]

theorem certificateChunk12_valid:certificateChunk12.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk13:List FourCertificate := [
  ⟨36,6,33,27, [0,12,24,36,49,61,73,85,97,109,58,17,0,12,24,36,49,61,73,85,97,109,58,17,0,12,24,36,49,61,73,85,97,109,58,17]⟩,
  ⟨36,6,33,28, [0,12,25,37,50,62,75,87,100,112,60,17,0,12,25,37,50,62,75,87,100,112,60,17,0,12,25,37,50,62,75,87,100,112,60,17]⟩,
  ⟨36,6,33,29, [0,13,26,38,51,64,77,90,103,115,62,18,0,13,26,38,51,64,77,90,103,115,62,18,0,13,26,38,51,64,77,90,103,115,62,18]⟩,
  ⟨36,6,34,31, [0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,76,24,0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,76,24]⟩,
  ⟨36,6,35,32, [0,5,10,14,19,23,28,33,37,42,46,51,56,60,65,69,74,79,83,88,93,97,102,106,111,116,120,125,129,134,139,143,148,152,88,30]⟩,
  ⟨36,7,31,18, [13,28,44,59,74,34,14,10,25,40,56,71,31,11,7,22,37,53,68,28,8,3,19,34,50,65,25,5,0,16,31,47,62,77,37,17]⟩,
  ⟨36,7,32,19, [0,13,25,38,51,64,76,32,8,0,13,25,38,51,64,76,32,8,0,13,25,38,51,64,76,32,8,0,13,25,38,51,64,76,32,8]⟩,
  ⟨36,7,33,20, [0,10,20,30,40,50,60,70,80,89,41,12,0,10,20,30,40,50,60,70,80,89,41,12,0,10,20,30,40,50,60,70,80,89,41,12]⟩,
  ⟨36,7,34,21, [0,7,14,20,27,34,41,48,55,61,68,75,82,89,96,102,50,16,0,7,14,20,27,34,41,48,55,61,68,75,82,89,96,102,50,16]⟩,
  ⟨36,7,35,22, [0,4,7,11,14,18,21,25,28,32,35,39,42,46,49,53,57,60,64,67,71,74,78,81,85,88,92,95,99,102,106,109,113,116,60,21]⟩,
  ⟨36,7,35,23, [0,4,8,11,15,19,22,26,30,33,37,40,44,48,51,55,59,62,66,70,73,77,80,84,88,91,95,99,102,106,110,113,117,120,63,22]⟩,
  ⟨37,5,24,20, [3,5,25,9,12,31,16,18,38,22,24,44,28,31,50,35,37,0,2,22,6,9,28,12,15,34,19,21,41,25,28,47,32,34,53,38,40]⟩,
  ⟨37,5,25,22, [54,36,34,51,33,30,47,29,27,44,26,24,40,22,20,37,19,17,34,16,13,30,12,10,27,9,7,23,5,3,20,2,0,17,57,39,37]⟩,
  ⟨37,5,26,23, [48,27,21,34,13,7,20,59,38,31,45,24,17,31,10,3,17,55,34,28,41,20,14,27,6,0,13,52,31,24,38,17,10,24,62,41,35]⟩,
  ⟨37,5,26,24, [50,29,22,36,14,7,21,61,40,33,46,25,18,32,11,4,17,57,36,29,43,22,14,28,7,0,14,54,32,25,39,18,11,25,64,43,36]⟩,
  ⟨37,5,27,25, [43,19,7,17,55,30,18,28,66,41,29,40,15,3,14,51,26,14,25,62,37,26,36,11,0,10,47,22,11,21,58,34,22,32,69,45,33]⟩,
  ⟨37,5,27,26, [45,20,7,18,56,32,19,29,68,43,30,41,16,4,14,52,28,15,25,64,39,27,37,12,0,10,48,24,11,22,60,35,23,33,71,47,34]⟩,
  ⟨37,5,29,31, [33,68,35,9,11,46,81,48,22,24,59,26,0,2,37,72,39,13,15,50,85,52,26,28,63,30,4,6,41,76,43,17,19,54,89,57,31]⟩,
  ⟨37,6,29,20, [27,52,20,7,11,36,62,30,17,20,46,14,0,4,30,56,23,10,14,40,65,33,20,23,49,17,4,7,33,59,27,13,17,43,68,36,23]⟩,
  ⟨37,6,30,21, [20,44,67,31,13,14,37,60,24,7,7,30,54,18,0,0,24,47,70,34,17,17,40,64,28,10,10,34,57,21,3,4,27,50,73,38,20]⟩]

theorem certificateChunk13_valid:certificateChunk13.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk14:List FourCertificate := [
  ⟨37,6,30,22, [21,45,69,33,14,14,38,62,26,7,7,31,55,19,0,0,24,48,72,36,17,17,41,65,29,10,10,34,58,22,3,3,27,51,75,40,21]⟩,
  ⟨37,6,31,23, [17,38,60,81,41,17,14,35,56,77,38,14,10,31,53,74,34,10,7,28,49,70,31,7,3,24,46,67,27,3,0,21,42,63,84,45,21]⟩,
  ⟨37,6,31,24, [18,40,62,84,44,19,15,36,58,80,40,15,11,33,55,77,36,11,7,29,51,73,33,8,4,25,47,69,29,4,0,22,44,66,87,47,22]⟩,
  ⟨37,6,32,25, [15,34,52,71,90,46,16,7,26,45,64,82,38,8,0,19,37,56,75,94,50,19,11,30,49,67,86,42,12,4,22,41,60,79,97,53,23]⟩,
  ⟨37,6,33,26, [12,27,43,58,74,89,105,56,21,8,23,39,54,70,85,101,52,17,4,20,35,51,66,81,97,48,13,0,16,31,47,62,78,93,108,60,24]⟩,
  ⟨37,6,33,27, [12,28,44,60,76,92,108,58,21,8,24,40,56,72,88,104,54,17,4,20,36,52,68,84,100,50,13,0,16,32,48,64,80,96,111,62,25]⟩,
  ⟨37,6,34,30, [8,21,34,47,60,73,86,98,111,124,69,23,4,17,30,43,55,68,81,94,107,120,65,19,0,12,25,38,51,64,77,90,103,116,128,73,27]⟩,
  ⟨37,6,35,31, [4,13,22,30,39,48,57,66,74,83,92,101,110,118,127,136,76,24,0,8,17,26,35,44,52,61,70,79,88,96,105,114,123,132,140,80,28]⟩,
  ⟨37,6,35,32, [5,14,23,32,41,50,59,68,77,86,95,104,113,122,131,140,79,25,0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,84,30]⟩,
  ⟨37,7,33,19, [9,22,34,47,59,72,84,39,14,6,19,31,44,56,69,81,36,11,3,15,28,40,53,66,78,33,8,0,12,25,37,50,62,75,87,42,18]⟩,
  ⟨37,7,33,20, [9,22,35,48,61,74,87,41,15,6,19,32,45,58,71,84,38,12,3,16,29,42,55,68,81,35,9,0,13,26,39,52,65,78,90,44,18]⟩,
  ⟨37,7,34,21, [7,17,27,37,47,57,67,77,87,97,47,16,3,13,23,33,44,54,64,74,84,94,44,13,0,10,20,30,40,50,60,70,80,90,100,51,20]⟩,
  ⟨37,7,35,22, [3,10,17,24,31,38,45,52,59,66,72,79,86,93,100,107,53,17,0,7,14,21,27,34,41,48,55,62,69,76,83,90,97,104,110,56,20]⟩,
  ⟨37,7,36,23, [0,4,7,11,14,18,22,25,29,32,36,39,43,47,50,54,57,61,64,68,72,75,79,82,86,89,93,97,100,104,107,111,114,118,121,63,22]⟩,
  ⟨37,7,36,24, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,106,110,113,117,121,124,65,22]⟩,
  ⟨38,5,25,21, [0,1,20,3,4,23,6,7,26,9,11,30,13,14,33,16,17,36,19,20,39,22,23,43,26,27,46,29,30,49,32,33,52,35,36,55,39,40]⟩,
  ⟨38,5,26,23, [51,31,27,44,24,20,37,17,14,30,10,7,23,3,0,16,57,38,34,51,31,27,44,24,20,37,17,14,30,10,7,23,3,0,16,57,38,34]⟩,
  ⟨38,5,27,24, [49,26,18,31,8,0,13,52,29,21,35,12,4,17,56,33,25,38,15,7,20,59,36,29,42,19,11,24,63,40,32,45,22,14,27,66,44,36]⟩,
  ⟨38,5,27,25, [50,27,19,32,9,0,14,54,31,22,36,13,4,17,58,35,26,39,16,8,21,61,38,30,43,20,11,25,65,42,33,47,24,15,28,68,46,37]⟩,
  ⟨38,5,28,26, [39,13,0,9,47,21,7,17,54,28,15,24,62,36,22,32,69,43,30,39,13,0,9,47,21,7,17,54,28,15,24,62,36,22,32,69,43,30]⟩]

theorem certificateChunk14_valid:certificateChunk14.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk15:List FourCertificate := [
  ⟨38,5,29,30, [39,77,47,25,31,69,38,17,23,60,30,9,14,52,22,0,6,44,81,51,30,35,73,43,21,27,65,34,13,19,56,26,5,10,48,85,55,34]⟩,
  ⟨38,5,30,31, [27,62,27,0,2,36,70,36,9,10,45,79,44,18,19,53,87,53,26,27,62,27,0,2,36,70,36,9,10,45,79,44,18,19,53,87,53,26]⟩,
  ⟨38,5,30,32, [28,63,28,0,2,37,72,37,9,10,46,81,46,18,19,54,89,55,27,28,63,28,0,2,37,72,37,9,10,46,81,46,18,19,54,89,55,27]⟩,
  ⟨38,6,29,20, [32,60,30,19,25,54,23,13,19,48,17,6,13,41,11,0,6,35,63,33,22,29,57,26,16,22,51,20,10,16,44,14,3,10,38,66,36,25]⟩,
  ⟨38,6,30,21, [23,49,15,0,3,29,55,22,7,10,36,62,28,13,16,42,68,35,20,23,49,15,0,3,29,55,22,7,10,36,62,28,13,16,42,68,35,20]⟩,
  ⟨38,6,31,22, [20,44,67,30,11,10,34,57,20,0,0,24,47,71,33,14,13,37,61,23,4,3,27,51,74,37,17,17,40,64,27,7,7,30,54,77,40,21]⟩,
  ⟨38,6,31,23, [20,45,69,31,11,10,34,59,21,0,0,24,48,73,35,14,13,38,62,24,4,3,27,52,76,38,18,17,41,66,28,7,7,31,55,79,42,21]⟩,
  ⟨38,6,32,24, [14,35,57,78,37,11,7,28,50,71,30,4,0,21,43,64,85,44,18,14,35,57,78,37,11,7,28,50,71,30,4,0,21,43,64,85,44,18]⟩,
  ⟨38,6,33,25, [15,33,52,70,88,43,12,4,22,41,59,77,96,50,20,11,29,48,66,85,39,9,0,18,37,55,74,92,47,16,7,26,44,63,81,99,54,23]⟩,
  ⟨38,6,33,26, [15,34,53,72,91,45,13,4,23,42,61,80,99,53,21,12,30,49,68,87,41,9,0,19,38,57,76,95,49,17,8,27,46,65,84,102,56,24]⟩,
  ⟨38,6,35,29, [8,21,33,45,58,70,82,95,107,119,64,19,0,13,25,37,49,62,74,86,99,111,123,68,23,4,17,29,41,54,66,78,91,103,115,127,72,27]⟩,
  ⟨38,6,35,30, [8,21,34,46,59,72,84,97,109,122,66,19,0,13,25,38,50,63,76,88,101,114,126,70,24,4,17,29,42,55,67,80,93,105,118,130,74,28]⟩,
  ⟨38,6,35,31, [8,21,34,47,60,73,86,99,112,125,68,20,0,13,26,39,51,64,77,90,103,116,129,72,24,4,17,30,43,56,69,82,95,108,121,133,76,28]⟩,
  ⟨38,6,36,32, [0,9,18,27,35,44,53,62,71,80,88,97,106,115,124,133,141,79,25,0,9,18,27,35,44,53,62,71,80,88,97,106,115,124,133,141,79,25]⟩,
  ⟨38,7,33,19, [13,28,43,59,74,31,9,3,19,34,50,65,80,37,15,10,25,40,56,71,28,6,0,16,31,47,62,77,34,12,7,22,37,53,68,83,40,18]⟩,
  ⟨38,7,34,20, [7,19,32,45,58,70,83,36,10,0,13,26,39,51,64,77,89,42,16,7,19,32,45,58,70,83,36,10,0,13,26,39,51,64,77,89,42,16]⟩,
  ⟨38,7,35,21, [6,16,26,36,46,55,65,75,85,95,44,13,0,9,19,29,39,49,59,69,78,88,98,47,16,3,13,23,32,42,52,62,72,82,92,101,50,19]⟩,
  ⟨38,7,36,23, [0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,56,18,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,56,18]⟩,
  ⟨38,7,37,24, [0,4,8,11,15,18,22,26,29,33,36,40,44,47,51,54,58,62,65,69,72,76,80,83,87,90,94,98,101,105,108,112,116,119,123,126,66,23]⟩,
  ⟨39,5,27,24, [47,26,21,37,15,10,26,5,0,16,57,36,31,47,26,21,37,15,10,26,5,0,16,57,36,31,47,26,21,37,15,10,26,5,0,16,57,36,31]⟩]

theorem certificateChunk15_valid:certificateChunk15.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk12_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk13_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk14_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk15_valid
EXACT_R5_SOURCE_18
printf '%s  %s\n' '2f146af69ecb77a69679ce8f52dfe2b5faf8ebdb45ad424bdd2280ebbd0f6f58' 'PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.lean <<'EXACT_R5_SOURCE_19'
import PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk12.all FourCertificate.valid=true:=certificateChunk12_valid
example : certificateChunk13.all FourCertificate.valid=true:=certificateChunk13_valid
example : certificateChunk14.all FourCertificate.valid=true:=certificateChunk14_valid
example : certificateChunk15.all FourCertificate.valid=true:=certificateChunk15_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk12_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk13_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk14_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk15_valid
EXACT_R5_SOURCE_19
printf '%s  %s\n' '24bd0b3ec6aba4d12bb9a7984f92a18bb116ce339a358420191fa489ecc0c362' 'AuditPureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.lean <<'EXACT_R5_SOURCE_20'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk16:List FourCertificate := [
  ⟨39,5,28,25, [48,23,14,26,66,41,32,44,20,10,23,62,38,28,41,16,7,19,59,34,25,37,13,3,16,55,31,21,34,9,0,12,52,27,18,30,69,45,35]⟩,
  ⟨39,5,28,26, [49,25,15,27,68,43,33,46,21,11,23,64,40,29,42,18,7,20,60,36,26,38,14,3,16,57,32,22,35,10,0,12,53,29,18,31,71,47,37]⟩,
  ⟨39,5,29,28, [44,16,0,9,48,20,4,13,52,24,8,17,56,28,12,21,60,32,16,25,64,36,20,29,68,40,24,33,72,44,28,37,76,48,32,41,79,51,35]⟩,
  ⟨39,5,29,29, [45,17,0,9,49,21,4,13,53,25,8,17,57,29,12,21,61,33,16,25,65,37,20,29,69,41,24,33,73,45,28,37,77,49,32,41,81,53,36]⟩,
  ⟨39,5,30,31, [30,68,36,13,17,55,23,0,5,43,80,48,25,30,68,36,13,17,55,23,0,5,43,80,48,25,30,68,36,13,17,55,23,0,5,43,80,48,25]⟩,
  ⟨39,6,30,21, [25,54,22,10,15,44,12,0,6,35,63,31,19,25,54,22,10,15,44,12,0,6,35,63,31,19,25,54,22,10,15,44,12,0,6,35,63,31,19]⟩,
  ⟨39,6,31,22, [26,52,17,0,3,29,56,20,4,6,32,59,23,7,9,36,62,27,10,13,39,66,30,13,16,42,69,33,17,19,46,72,37,20,23,49,75,40,23]⟩,
  ⟨39,6,32,23, [20,44,68,29,8,6,30,54,78,39,18,17,41,64,25,4,3,27,51,75,36,14,13,37,61,22,1,0,24,47,71,32,11,10,34,58,81,42,21]⟩,
  ⟨39,6,32,24, [21,46,70,31,9,7,32,56,81,42,19,18,42,67,28,5,4,28,53,77,38,16,14,39,63,24,2,0,25,49,74,35,12,11,35,60,84,45,23]⟩,
  ⟨39,6,33,25, [11,32,54,76,32,5,0,21,43,65,86,43,16,11,32,54,76,32,5,0,21,43,65,86,43,16,11,32,54,76,32,5,0,21,43,65,86,43,16]⟩,
  ⟨39,6,35,29, [12,28,44,60,76,92,108,56,15,0,16,32,48,64,80,96,112,60,19,4,20,36,52,68,84,100,116,64,23,8,24,40,56,72,88,104,120,68,27]⟩,
  ⟨39,6,36,30, [0,12,24,37,49,62,74,86,99,111,123,66,19,0,12,24,37,49,62,74,86,99,111,123,66,19,0,12,24,37,49,62,74,86,99,111,123,66,19]⟩,
  ⟨39,6,36,31, [0,12,25,38,50,63,76,88,101,114,126,68,20,0,12,25,38,50,63,76,88,101,114,126,68,20,0,12,25,38,50,63,76,88,101,114,126,68,20]⟩,
  ⟨39,7,34,20, [12,28,44,59,75,30,6,0,16,31,47,62,78,33,9,3,19,34,50,66,81,36,13,6,22,37,53,69,84,39,16,9,25,41,56,72,87,42,19]⟩,
  ⟨39,7,35,21, [9,22,35,48,61,74,87,38,10,0,12,25,38,51,64,77,90,41,13,3,16,29,42,54,67,80,93,44,16,6,19,32,45,58,71,84,96,47,19]⟩,
  ⟨39,7,36,22, [0,10,20,30,40,50,60,70,80,90,100,47,14,0,10,20,30,40,50,60,70,80,90,100,47,14,0,10,20,30,40,50,60,70,80,90,100,47,14]⟩,
  ⟨39,7,37,23, [3,10,17,24,31,37,44,51,58,65,72,79,86,92,99,106,113,56,18,0,7,13,20,27,34,41,48,55,62,68,75,82,89,96,103,110,116,59,21]⟩,
  ⟨39,7,38,24, [0,4,7,11,14,18,21,25,28,32,35,39,43,46,50,53,57,60,64,67,71,74,78,81,85,89,92,96,99,103,106,110,113,117,120,124,127,66,23]⟩,
  ⟨39,7,38,25, [0,4,8,11,15,19,22,26,30,33,37,40,44,48,51,55,59,62,66,70,73,77,81,84,88,91,95,99,102,106,110,113,117,121,124,128,131,69,24]⟩,
  ⟨40,5,29,27, [49,23,11,23,64,38,26,38,12,0,12,53,27,15,27,68,42,30,42,16,4,16,57,31,19,31,72,46,34,46,20,8,20,61,35,23,35,75,49,37]⟩]

theorem certificateChunk16_valid:certificateChunk16.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk17:List FourCertificate := [
  ⟨40,5,31,32, [38,76,42,17,21,59,25,0,4,42,80,46,21,25,63,29,4,8,46,84,50,25,29,67,33,8,12,50,88,54,29,33,71,37,12,16,54,92,59,34]⟩,
  ⟨40,6,31,21, [31,59,25,13,18,46,13,0,5,34,62,28,16,21,49,16,3,8,37,65,32,19,24,53,19,6,12,40,68,35,22,27,56,22,9,15,43,71,38,25]⟩,
  ⟨40,6,32,23, [2,29,55,18,0,2,29,55,18,0,2,29,55,18,0,2,29,55,18,0,2,29,55,18,0,2,29,55,18,0,2,29,55,18,0,2,29,55,18,0]⟩,
  ⟨40,6,33,24, [21,45,69,28,6,4,28,52,76,35,12,11,35,59,83,42,19,17,42,66,25,2,0,24,49,73,32,9,7,31,55,80,39,16,14,38,62,86,46,23]⟩,
  ⟨40,6,33,25, [21,46,71,30,5,3,28,53,78,37,13,10,35,60,85,44,20,17,42,67,26,2,0,25,49,74,33,9,7,32,57,81,40,16,14,39,64,88,47,23]⟩,
  ⟨40,6,35,27, [0,18,37,56,75,93,44,10,0,18,37,56,75,93,44,10,0,18,37,56,75,93,44,10,0,18,37,56,75,93,44,10,0,18,37,56,75,93,44,10]⟩,
  ⟨40,6,35,28, [0,19,39,58,77,96,47,11,0,19,39,58,77,96,47,11,0,19,39,58,77,96,47,11,0,19,39,58,77,96,47,11,0,19,39,58,77,96,47,11]⟩,
  ⟨40,6,36,29, [0,16,31,47,63,79,95,110,56,15,0,16,31,47,63,79,95,110,56,15,0,16,31,47,63,79,95,110,56,15,0,16,31,47,63,79,95,110,56,15]⟩,
  ⟨40,6,36,30, [0,16,32,49,65,81,97,113,59,16,0,16,32,49,65,81,97,113,59,16,0,16,32,49,65,81,97,113,59,16,0,16,32,49,65,81,97,113,59,16]⟩,
  ⟨40,6,37,32, [9,21,34,47,60,72,85,98,111,123,136,76,26,4,17,30,43,55,68,81,94,106,119,132,72,21,0,13,26,38,51,64,77,89,102,115,128,140,80,30]⟩,
  ⟨40,7,35,20, [0,15,30,46,61,76,30,6,0,15,30,46,61,76,30,6,0,15,30,46,61,76,30,6,0,15,30,46,61,76,30,6,0,15,30,46,61,76,30,6]⟩,
  ⟨40,7,37,22, [7,17,27,36,46,56,66,76,86,95,105,51,18,4,14,23,33,43,53,63,72,82,92,102,48,15,0,10,20,30,40,50,59,69,79,89,99,108,54,21]⟩,
  ⟨40,7,37,23, [7,17,27,37,47,57,68,78,88,98,108,53,18,3,14,24,34,44,54,64,74,84,95,105,50,15,0,10,20,30,41,51,61,71,81,91,101,111,57,22]⟩,
  ⟨40,7,38,24, [0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,118,59,19,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,118,59,19]⟩,
  ⟨40,7,39,25, [0,4,7,11,15,18,22,25,29,32,36,40,43,47,50,54,57,61,65,68,72,75,79,82,86,90,93,97,100,104,107,111,115,118,122,125,129,132,69,24]⟩,
  ⟨40,7,39,26, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,106,110,113,117,121,124,128,132,135,71,24]⟩,
  ⟨41,5,27,23, [0,1,21,3,4,25,6,7,28,10,10,31,13,14,34,16,17,38,19,20,41,23,23,44,26,27,47,29,30,51,32,33,54,36,36,57,39,40,60,42,43]⟩,
  ⟨41,5,29,27, [55,31,22,37,13,4,19,63,38,29,44,20,11,26,70,46,37,52,27,18,33,9,0,15,59,35,26,41,16,7,22,66,42,33,48,24,15,30,73,49,40]⟩,
  ⟨41,5,30,28, [48,21,7,18,60,32,18,30,71,43,30,41,13,0,11,52,25,11,22,63,36,22,33,75,47,33,45,17,3,15,56,28,15,26,67,40,26,37,78,51,37]⟩,
  ⟨41,5,30,29, [50,22,7,19,61,34,19,30,73,45,31,42,14,0,11,54,26,11,23,65,37,23,34,77,49,34,46,18,4,15,57,30,15,27,69,41,27,38,80,53,38]⟩]

theorem certificateChunk17_valid:certificateChunk17.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk18:List FourCertificate := [
  ⟨41,6,32,22, [31,60,24,10,15,44,72,37,23,28,56,21,7,12,40,69,34,20,24,53,18,4,8,37,66,31,16,21,50,15,0,5,34,63,27,13,18,47,75,40,26]⟩,
  ⟨41,6,33,23, [25,51,77,39,20,21,48,74,35,17,18,44,71,32,13,15,41,67,29,10,11,38,64,25,7,8,34,61,22,3,5,31,57,19,0,1,28,54,80,42,23]⟩,
  ⟨41,6,33,24, [25,52,79,40,20,21,49,76,37,17,18,45,72,33,14,15,42,69,30,10,11,38,66,27,7,8,35,62,23,3,5,32,59,20,0,1,28,55,82,44,24]⟩,
  ⟨41,6,35,27, [19,41,63,85,38,7,0,22,45,67,89,42,11,4,26,48,70,92,46,15,8,30,52,74,96,49,18,11,34,56,78,100,53,22,15,37,59,81,103,57,26]⟩,
  ⟨41,6,36,28, [15,34,53,72,91,110,59,23,11,30,49,68,87,106,55,19,8,27,45,64,83,102,51,15,4,23,42,61,79,98,47,11,0,19,38,57,76,95,113,62,26]⟩,
  ⟨41,6,36,29, [16,35,54,74,93,113,61,23,12,31,51,70,89,109,57,20,8,27,47,66,85,105,53,16,4,23,43,62,82,101,49,12,0,20,39,58,78,97,116,65,27]⟩,
  ⟨41,7,36,21, [12,28,44,59,75,90,42,17,9,25,40,56,72,87,39,13,6,22,37,53,69,84,36,10,3,19,34,50,65,81,33,7,0,15,31,47,62,78,93,45,20]⟩,
  ⟨41,7,37,22, [10,23,36,49,62,75,87,100,48,18,7,20,33,46,58,71,84,97,45,15,4,17,29,42,55,68,81,94,42,12,0,13,26,39,52,65,78,91,103,51,21]⟩,
  ⟨41,7,38,23, [6,16,26,36,46,56,66,76,86,96,106,50,15,0,10,20,30,40,49,59,69,79,89,99,109,53,18,3,13,23,33,43,53,63,73,83,93,103,112,56,21]⟩,
  ⟨41,7,39,24, [3,10,17,23,30,37,44,51,58,64,71,78,85,92,99,105,112,119,59,19,0,6,13,20,27,34,41,47,54,61,68,75,82,88,95,102,109,116,122,62,22]⟩,
  ⟨41,7,39,25, [4,11,18,25,32,39,46,53,60,67,74,81,88,95,102,109,116,123,62,20,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,119,126,66,24]⟩,
  ⟨41,7,40,26, [0,4,8,11,15,18,22,26,29,33,36,40,44,47,51,54,58,62,65,69,73,76,80,83,87,91,94,98,101,105,109,112,116,119,123,127,130,134,137,72,25]⟩,
  ⟨42,5,29,26, [60,37,32,49,27,21,39,16,11,28,6,0,18,63,41,35,53,30,25,42,20,14,32,9,4,21,67,44,39,56,34,28,46,23,18,35,13,7,25,70,48,42]⟩,
  ⟨42,5,30,27, [36,10,0,14,57,32,22,36,10,0,14,57,32,22,36,10,0,14,57,32,22,36,10,0,14,57,32,22,36,10,0,14,57,32,22,36,10,0,14,57,32,22]⟩,
  ⟨42,5,30,28, [36,11,0,14,58,33,22,36,11,0,14,58,33,22,36,11,0,14,58,33,22,36,11,0,14,58,33,22,36,11,0,14,58,33,22,36,11,0,14,58,33,22]⟩,
  ⟨42,5,31,30, [50,20,4,15,57,28,12,22,65,36,19,30,73,44,27,38,81,51,35,46,16,0,11,53,24,8,19,61,32,16,26,69,40,23,34,77,47,31,42,84,55,39]⟩,
  ⟨42,6,32,22, [33,64,31,19,26,58,24,13,20,52,18,6,14,45,12,0,8,39,70,37,25,33,64,31,19,26,58,24,13,20,52,18,6,14,45,12,0,8,39,70,37,25]⟩,
  ⟨42,6,33,23, [24,53,16,0,4,34,63,26,10,14,43,72,36,20,24,53,16,0,4,34,63,26,10,14,43,72,36,20,24,53,16,0,4,34,63,26,10,14,43,72,36,20]⟩,
  ⟨42,6,35,26, [0,25,50,74,30,4,0,25,50,74,30,4,0,25,50,74,30,4,0,25,50,74,30,4,0,25,50,74,30,4,0,25,50,74,30,4,0,25,50,74,30,4]⟩,
  ⟨42,6,36,27, [0,21,43,65,86,38,7,0,21,43,65,86,38,7,0,21,43,65,86,38,7,0,21,43,65,86,38,7,0,21,43,65,86,38,7,0,21,43,65,86,38,7]⟩]

theorem certificateChunk18_valid:certificateChunk18.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk19:List FourCertificate := [
  ⟨42,6,36,28, [0,23,45,67,89,41,8,0,23,45,67,89,41,8,0,23,45,67,89,41,8,0,23,45,67,89,41,8,0,23,45,67,89,41,8,0,23,45,67,89,41,8]⟩,
  ⟨42,6,37,30, [16,36,55,75,94,114,60,21,8,28,47,67,86,106,52,13,0,20,39,59,79,98,118,64,25,12,32,51,71,90,110,56,17,4,24,43,63,82,102,121,68,29]⟩,
  ⟨42,7,37,21, [13,28,43,59,74,89,40,14,6,22,37,52,68,83,34,8,0,16,31,46,62,77,92,43,17,9,25,40,56,71,86,37,11,3,19,34,49,65,80,95,46,20]⟩,
  ⟨42,7,37,22, [13,29,45,60,76,92,42,15,7,22,38,54,70,86,36,8,0,16,32,48,64,79,95,45,18,10,26,41,57,73,89,39,12,3,19,35,51,67,83,98,48,21]⟩,
  ⟨42,7,38,23, [7,20,33,46,59,72,85,98,44,12,0,13,26,39,52,65,78,91,104,51,19,7,20,33,46,59,72,85,98,44,12,0,13,26,39,52,65,78,91,104,51,19]⟩,
  ⟨42,7,39,24, [0,10,20,30,40,50,60,70,80,90,100,110,53,16,0,10,20,30,40,50,60,70,80,90,100,110,53,16,0,10,20,30,40,50,60,70,80,90,100,110,53,16]⟩,
  ⟨42,7,41,27, [0,4,8,11,15,19,22,26,30,33,37,40,44,48,51,55,59,62,66,70,73,77,81,84,88,91,95,99,102,106,110,113,117,121,124,128,132,135,139,142,75,26]⟩,
  ⟨43,5,30,26, [58,33,27,44,20,13,30,6,0,16,61,37,31,47,23,17,34,9,3,20,65,40,34,51,27,20,37,13,7,23,68,44,38,54,30,24,41,16,10,27,71,47,41]⟩,
  ⟨43,5,30,27, [59,35,28,45,21,14,31,7,0,17,63,39,32,49,25,18,35,11,4,20,66,42,35,52,28,21,38,14,7,24,70,46,39,56,32,25,42,18,11,28,73,49,42]⟩,
  ⟨43,5,32,32, [50,19,0,10,54,23,4,14,58,27,8,18,62,31,12,22,66,35,16,26,70,39,20,30,74,43,24,34,78,47,28,38,82,51,32,42,86,55,36,46,90,59,40]⟩,
  ⟨43,6,33,23, [35,67,32,19,26,57,22,9,16,48,13,0,6,38,70,35,22,29,61,25,12,19,51,16,3,10,41,73,38,25,32,64,29,15,22,54,19,6,13,45,76,41,28]⟩,
  ⟨43,6,34,24, [30,60,21,4,7,37,66,28,10,14,43,73,34,17,20,50,79,41,23,27,56,18,0,4,33,63,24,7,10,40,69,31,13,17,46,76,37,20,23,53,82,44,27]⟩,
  ⟨43,6,35,25, [23,50,77,35,13,13,40,67,25,3,3,30,57,84,42,20,20,47,74,32,10,10,37,64,22,0,0,27,54,81,39,17,17,44,71,29,7,7,34,61,87,45,23]⟩,
  ⟨43,6,35,26, [25,52,80,38,15,14,42,70,27,4,4,32,59,87,45,21,21,49,77,34,11,11,39,66,24,1,0,28,56,84,41,18,18,45,73,31,8,7,35,63,90,48,25]⟩,
  ⟨43,6,36,27, [21,46,71,96,50,22,18,43,67,92,46,18,14,39,64,89,43,15,11,35,60,85,39,11,7,32,57,82,36,8,3,28,53,78,32,4,0,25,50,75,99,53,25]⟩,
  ⟨43,7,38,22, [12,28,43,59,75,90,39,11,3,18,34,50,65,81,96,45,18,9,25,40,56,71,87,36,8,0,15,31,47,62,78,93,42,14,6,22,37,53,68,84,99,48,21]⟩,
  ⟨43,7,39,23, [10,23,36,49,61,74,87,100,45,13,0,13,26,39,52,65,77,90,103,48,16,4,16,29,42,55,68,81,93,106,51,19,7,20,32,45,58,71,84,97,109,54,22]⟩,
  ⟨43,7,40,25, [7,17,27,38,48,58,68,78,89,99,109,119,59,20,4,14,24,34,44,55,65,75,85,95,106,116,56,17,0,10,21,31,41,51,61,72,82,92,102,112,122,63,24]⟩,
  ⟨43,7,41,26, [3,10,17,24,31,38,45,52,59,66,73,80,87,94,101,108,115,122,129,65,21,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,119,126,132,68,24]⟩,
  ⟨43,7,42,27, [0,4,7,11,15,18,22,25,29,32,36,40,43,47,50,54,58,61,65,68,72,75,79,83,86,90,93,97,101,104,108,111,115,118,122,126,129,133,136,140,143,75,26]⟩]

theorem certificateChunk19_valid:certificateChunk19.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk16_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk17_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk18_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk19_valid
EXACT_R5_SOURCE_20
printf '%s  %s\n' '0971cfbba1b69de6c94ddcf93b1f45d314ae3a4acea5f9513b1c0acdabe6be44' 'PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.lean <<'EXACT_R5_SOURCE_21'
import PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk16.all FourCertificate.valid=true:=certificateChunk16_valid
example : certificateChunk17.all FourCertificate.valid=true:=certificateChunk17_valid
example : certificateChunk18.all FourCertificate.valid=true:=certificateChunk18_valid
example : certificateChunk19.all FourCertificate.valid=true:=certificateChunk19_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk16_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk17_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk18_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk19_valid
EXACT_R5_SOURCE_21
printf '%s  %s\n' '891d304c62d58c4db2c113a8ee4413ded78807ad9b247a69d27219a6a8d98385' 'AuditPureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.lean'|sha256sum -c -

cat > PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.lean <<'EXACT_R5_SOURCE_22'
import PureOriginalD0FourCertificateExactLiteralDataHeaderDec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
set_option maxHeartbeats 60000000
set_option maxRecDepth 64000
def certificateChunk20:List FourCertificate := [
  ⟨43,7,42,28, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,106,110,113,117,121,124,128,132,135,139,143,146,77,26]⟩,
  ⟨44,5,29,24, [0,1,23,3,4,26,6,7,29,9,10,32,13,14,36,16,17,39,19,20,42,22,23,45,25,26,48,29,30,52,32,33,55,35,36,58,38,39,61,41,42,64,45,46]⟩,
  ⟨44,5,30,26, [60,37,34,53,30,27,46,24,20,39,17,13,33,10,6,26,3,0,19,66,44,40,60,37,34,53,30,27,46,24,20,39,17,13,33,10,6,26,3,0,19,66,44,40]⟩,
  ⟨44,5,31,28, [60,34,25,42,16,8,24,70,45,36,53,27,18,35,9,0,17,63,38,29,45,20,11,28,74,48,40,56,30,22,38,13,4,20,67,41,33,49,23,15,31,77,52,43]⟩,
  ⟨44,6,35,25, [29,59,19,0,3,32,62,22,3,6,36,66,25,6,9,39,69,29,10,12,42,72,32,13,16,46,76,35,16,19,49,79,39,20,22,52,82,42,23,26,56,85,45,26]⟩,
  ⟨44,6,36,26, [13,41,68,24,0,0,27,54,81,38,14,13,41,68,24,0,0,27,54,81,38,14,13,41,68,24,0,0,27,54,81,38,14,13,41,68,24,0,0,27,54,81,38,14]⟩,
  ⟨44,6,37,28, [22,47,72,97,49,20,15,40,65,90,42,12,8,33,58,83,35,5,0,25,51,76,101,53,23,18,43,69,94,46,16,11,36,61,87,39,9,4,29,54,79,104,57,27]⟩,
  ⟨44,6,39,32, [16,36,55,75,95,115,57,14,0,20,40,59,79,99,119,61,18,4,24,43,63,83,103,123,65,22,8,28,47,67,87,107,127,69,26,12,32,51,71,91,111,130,73,30]⟩,
  ⟨44,7,38,22, [13,31,50,68,86,37,12,7,25,43,62,80,31,6,0,19,37,56,74,92,43,18,13,31,50,68,86,37,12,7,25,43,62,80,31,6,0,19,37,56,74,92,43,18]⟩,
  ⟨44,7,39,23, [13,29,44,60,76,92,39,9,0,16,32,48,63,79,95,42,13,3,19,35,51,67,82,98,45,16,7,22,38,54,70,86,101,48,19,10,26,41,57,73,89,104,51,22]⟩,
  ⟨44,7,41,25, [7,17,27,37,47,57,67,77,87,97,107,117,56,17,0,10,20,30,40,50,60,70,80,90,100,110,120,59,20,3,13,23,33,43,53,63,73,83,93,103,113,123,63,24]⟩,
  ⟨44,7,42,26, [0,7,14,21,28,34,41,48,55,62,69,76,82,89,96,103,110,117,124,130,65,21,0,7,14,21,28,34,41,48,55,62,69,76,82,89,96,103,110,117,124,130,65,21]⟩,
  ⟨44,7,42,27, [0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,119,126,133,68,22,0,7,14,21,28,35,42,49,56,63,70,77,84,91,98,105,112,119,126,133,68,22]⟩,
  ⟨45,5,32,30, [60,33,22,38,11,0,16,64,37,26,42,15,4,20,68,41,30,46,19,8,23,71,44,33,49,22,11,27,75,48,37,53,26,15,31,79,52,41,57,30,19,35,82,55,44]⟩,
  ⟨45,6,36,25, [3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0,3,32,61,20,0]⟩,
  ⟨45,6,36,26, [2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0,2,32,62,21,0]⟩,
  ⟨45,6,39,31, [12,35,57,80,103,49,11,0,23,46,69,92,114,60,22,12,35,57,80,103,49,11,0,23,46,69,92,114,60,22,12,35,57,80,103,49,11,0,23,46,69,92,114,60,22]⟩,
  ⟨45,7,40,24, [0,16,32,48,64,80,96,41,10,0,16,32,48,64,80,96,41,10,0,16,32,48,64,80,96,41,10,0,16,32,48,64,80,96,41,10,0,16,32,48,64,80,96,41,10]⟩,
  ⟨45,7,41,25, [10,23,36,49,63,76,89,102,115,56,21,7,20,33,46,59,72,86,99,112,53,17,3,17,30,43,56,69,82,95,109,50,14,0,13,26,40,53,66,79,92,105,118,60,24]⟩,
  ⟨45,7,42,26, [0,10,20,30,40,51,61,71,81,91,101,111,121,59,18,0,10,20,30,40,51,61,71,81,91,101,111,121,59,18,0,10,20,30,40,51,61,71,81,91,101,111,121,59,18]⟩]

theorem certificateChunk20_valid:certificateChunk20.all FourCertificate.valid=true:=by decide +kernel

def certificateChunk21:List FourCertificate := [
  ⟨46,5,30,25, [0,2,26,6,8,33,13,15,39,19,21,45,25,28,52,32,34,58,38,40,64,45,47,0,2,26,6,8,33,13,15,39,19,21,45,25,28,52,32,34,58,38,40,64,45,47]⟩,
  ⟨46,5,31,27, [69,47,44,66,43,41,62,40,37,59,37,34,56,33,31,52,30,27,49,26,24,46,23,21,42,20,17,39,16,14,35,13,11,32,10,7,29,6,4,25,3,0,22,72,50,48]⟩,
  ⟨46,5,33,31, [59,31,18,33,82,53,40,56,27,14,30,78,49,37,52,23,11,26,74,46,33,48,20,7,22,71,42,29,45,16,3,19,67,38,26,41,12,0,15,63,35,22,37,85,57,44]⟩,
  ⟨46,6,35,24, [40,74,38,25,34,68,31,19,27,62,25,13,21,55,19,6,15,49,13,0,8,43,77,41,28,37,71,35,22,30,65,28,16,24,59,22,9,18,52,16,3,12,46,80,44,31]⟩,
  ⟨46,6,36,25, [31,63,23,7,12,44,76,36,19,25,57,17,0,5,37,70,30,13,18,50,82,43,26,31,63,23,7,12,44,76,36,19,25,57,17,0,5,37,70,30,13,18,50,82,43,26]⟩,
  ⟨46,6,37,27, [29,60,90,47,24,26,56,87,43,21,22,53,83,40,17,19,49,80,36,14,15,46,77,33,11,12,43,73,30,7,9,39,70,26,4,5,36,66,23,0,2,32,63,93,50,28]⟩,
  ⟨46,6,39,30, [22,48,73,99,47,14,8,33,59,84,110,58,25,19,44,70,95,44,10,4,29,55,81,106,55,21,15,40,66,92,40,7,0,26,51,77,103,51,18,11,37,62,88,113,62,29]⟩,
  ⟨46,7,41,24, [13,29,44,60,76,92,107,51,20,10,25,41,57,73,88,104,48,17,6,22,38,54,70,85,101,45,14,3,19,35,51,66,82,98,42,10,0,16,32,47,63,79,95,110,54,23]⟩,
  ⟨46,7,42,25, [6,19,32,45,58,71,84,97,110,50,14,0,13,26,39,52,65,78,91,104,116,56,20,6,19,32,45,58,71,84,97,110,50,14,0,13,26,39,52,65,78,91,104,116,56,20]⟩,
  ⟨46,7,43,27, [7,17,28,38,48,58,69,79,89,99,110,120,130,65,23,4,14,24,35,45,55,65,75,86,96,106,116,127,62,19,0,11,21,31,41,52,62,72,82,93,103,113,123,133,69,26]⟩,
  ⟨46,7,45,30, [0,3,7,11,14,18,22,25,29,33,36,40,44,47,51,55,58,62,66,69,73,77,80,84,88,91,95,99,102,106,110,113,117,121,124,128,132,135,139,143,146,150,154,157,83,28]⟩,
  ⟨47,5,31,26, [0,0,24,3,4,27,6,7,31,9,10,34,13,13,37,16,17,40,19,20,44,22,23,47,26,26,50,29,30,53,32,33,57,35,36,60,39,39,63,42,43,66,45,46,69,48,49]⟩,
  ⟨47,5,32,28, [69,45,41,62,38,34,55,31,27,48,24,20,41,18,14,35,11,7,28,4,0,21,72,48,44,65,41,37,58,35,31,52,28,24,45,21,17,38,14,10,31,7,3,24,75,52,48]⟩,
  ⟨47,6,36,25, [39,74,36,22,30,64,26,12,20,55,17,3,11,45,80,42,28,36,71,33,19,26,61,23,9,17,52,14,0,7,42,77,39,25,33,68,30,15,23,58,20,6,14,49,83,45,31]⟩,
  ⟨47,6,37,26, [34,67,25,7,11,44,76,35,17,21,54,86,45,26,31,63,22,4,8,41,73,32,13,18,50,83,42,23,28,60,19,0,5,37,70,29,10,15,47,80,38,20,24,57,89,48,30]⟩,
  ⟨47,6,38,28, [28,59,90,44,20,21,52,83,38,13,14,45,76,31,7,7,38,69,24,0,1,31,62,93,48,24,25,55,86,41,17,18,49,79,34,10,11,42,73,27,3,4,35,66,96,51,27]⟩,
  ⟨47,6,39,29, [25,53,81,32,3,0,28,56,84,36,7,4,32,60,88,39,10,7,35,63,91,43,14,11,39,67,95,46,17,14,42,70,98,50,21,18,46,74,102,53,24,21,49,77,105,57,28]⟩,
  ⟨47,7,41,24, [15,34,53,71,90,36,7,0,19,37,56,74,93,39,10,3,22,40,59,78,96,42,13,6,25,43,62,81,99,45,17,9,28,46,65,84,102,48,20,12,31,50,68,87,105,51,23]⟩,
  ⟨47,7,42,25, [12,28,44,60,76,92,108,50,17,6,22,38,54,70,86,102,44,11,0,16,32,47,63,79,95,111,53,20,9,25,41,57,73,89,105,47,14,3,19,35,51,67,83,99,114,56,23]⟩,
  ⟨47,7,45,29, [4,11,18,25,32,39,46,53,60,67,74,81,88,96,103,110,117,124,131,138,145,74,24,0,7,14,21,28,35,43,50,57,64,71,78,85,92,99,106,113,120,127,134,141,148,78,28]⟩]

theorem certificateChunk21_valid:certificateChunk21.all FourCertificate.valid=true:=by decide +kernel

end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk20_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk21_valid
EXACT_R5_SOURCE_22
printf '%s  %s\n' 'b30f30a81efdcb3de1c5d85f6560fa6c127aa2b0fa3d83938410b2f9b6a338ad' 'PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.lean'|sha256sum -c -

cat > AuditPureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.lean <<'EXACT_R5_SOURCE_23'
import PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
example : certificateChunk20.all FourCertificate.valid=true:=certificateChunk20_valid
example : certificateChunk21.all FourCertificate.valid=true:=certificateChunk21_valid
end H3PureOriginalZeroDFourFrameAlternativeDec28
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk20_valid
#print axioms H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk21_valid
EXACT_R5_SOURCE_23
printf '%s  %s\n' '79fcf9a1ed492f7a4553e222ab87e48c1f29ced9a16d17af5cc6157f6bf0ba04' 'AuditPureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.lean'|sha256sum -c -

cat > PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.lean <<'EXACT_R5_SOURCE_24'
import PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29
import PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29
import PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29
import PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29
import PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29
import PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29
namespace H3PureOriginalZeroDFourFrameAlternativeDec28
def actualNewFourCertificates:List FourCertificate :=
 certificateChunk0 ++ certificateChunk1 ++ certificateChunk2 ++ certificateChunk3 ++ certificateChunk4 ++ certificateChunk5 ++ certificateChunk6 ++ certificateChunk7 ++ certificateChunk8 ++ certificateChunk9 ++ certificateChunk10 ++ certificateChunk11 ++ certificateChunk12 ++ certificateChunk13 ++ certificateChunk14 ++ certificateChunk15 ++ certificateChunk16 ++ certificateChunk17 ++ certificateChunk18 ++ certificateChunk19 ++ certificateChunk20 ++ certificateChunk21

def genuinelyNewNarrowFourAlternatives : List (ℕ×ℕ×ℕ×ℕ) :=
 actualNewFourCertificates.map FourCertificate.point

theorem allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts :
 actualNewFourCertificates.all FourCertificate.valid=true := by
   simp only [actualNewFourCertificates,List.all_append,certificateChunk0_valid,certificateChunk1_valid,certificateChunk2_valid,certificateChunk3_valid,certificateChunk4_valid,certificateChunk5_valid,certificateChunk6_valid,certificateChunk7_valid,certificateChunk8_valid,certificateChunk9_valid,certificateChunk10_valid,certificateChunk11_valid,certificateChunk12_valid,certificateChunk13_valid,certificateChunk14_valid,certificateChunk15_valid,certificateChunk16_valid,certificateChunk17_valid,certificateChunk18_valid,certificateChunk19_valid,certificateChunk20_valid,certificateChunk21_valid,Bool.and_true]

theorem eachGenuinelyNewNarrowFourAlternativePaysExactNumericReceipts
 (a t u m:ℕ)(p:(a,t,u,m)∈genuinelyNewNarrowFourAlternatives):Ready a t u m:=by
 change (a,t,u,m)∈actualNewFourCertificates.map FourCertificate.point at p
 obtain ⟨q,hq,eq⟩:=List.mem_map.mp p
 have pay:=List.all_eq_true.mp allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts q hq
 have paid:Ready q.a q.t q.u q.m:=
   check_true_gives_original_four_alternative_numeric_receipts _ _ _ _ _ pay
 have ep:q.point=(a,t,u,m):=eq
 have ea:q.a=a:=congrArg Prod.fst ep
 have et:q.t=t:=congrArg (fun p=>p.2.1) ep
 have eu:q.u=u:=congrArg (fun p=>p.2.2.1) ep
 have em:q.m=m:=congrArg (fun p=>p.2.2.2) ep
 simpa only [ea,et,eu,em] using paid

#print axioms allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts
#print axioms eachGenuinelyNewNarrowFourAlternativePaysExactNumericReceipts
end H3PureOriginalZeroDFourFrameAlternativeDec28
EXACT_R5_SOURCE_24
printf '%s  %s\n' '0787f5dd9a370dda8ae5e5b64dd4b3374560af6dc8ca8611dd46e2af86980dc7' 'PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.lean'|sha256sum -c -

cat > AuditPureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.lean <<'EXACT_R5_SOURCE_25'
import PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28
open H3PureOriginalZeroDFourFrameAlternativeDec28
example : actualNewFourCertificates.all FourCertificate.valid=true :=
 allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts
example (a t u m:ℕ)(p:(a,t,u,m)∈genuinelyNewNarrowFourAlternatives):
 Ready a t u m:=eachGenuinelyNewNarrowFourAlternativePaysExactNumericReceipts a t u m p
#print axioms allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts
#print axioms eachGenuinelyNewNarrowFourAlternativePaysExactNumericReceipts
EXACT_R5_SOURCE_25
printf '%s  %s\n' '59d7f0faca612c6d466ad735acfd55a66ba97d13fc74c34efce4b17cd1396971' 'AuditPureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.lean'|sha256sum -c -

cat > ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean <<'EXACT_R5_SOURCE_26'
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
EXACT_R5_SOURCE_26
printf '%s  %s\n' '88bee36da979ffae5d7267104e263a7629d8e4e70ccee378392d1497a5a3da39' 'ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean'|sha256sum -c -

cat > AuditActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean <<'EXACT_R5_SOURCE_27'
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
EXACT_R5_SOURCE_27
printf '%s  %s\n' '139c2a0e4975df0fe09357d81ee9f41a551cb92dd916fe2b9e8cc0d779c8ba3f' 'AuditActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29.lean'|sha256sum -c -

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
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
if test -f ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.olean && test -f H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.olean;then run_stage ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28-Strict-Type-Independent-K-Dec29R5.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_subinterval_provides_every_physical_ready || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28;fi
if test -f H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.olean;then run_stage H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29 H3-FBFC-Existing-CrossRange-Exact-Rank-Cost-H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3OriginalRankTopPhaseAffineNumericWindowDec28.original_cross_range_exact_rank_cost_iff_affine_constraints_dec29 H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_cross_range_rank_cost_window_iff_numeric_and_exact_guards_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29;fi
if test -f ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.olean && test -f H3ExistingCrossRangeExactRankAndRoundedCostGuardsAffinePhaseDec29.actual-K-accepted;then run_stage ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29 H3-FBFC-Existing-CrossRange-Exact-Rank-Cost-ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29-Strict-Type-Independent-K-Dec29R5.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_cross_range_enough_iff_some_exact_rank_cost_paid_window_dec29 RectangularH3.Backwards107.YearEnd.actual_original_cross_range_exact_enough_consumes_existing_grid_geometry_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29;fi
if test -f H3OriginalBroadScalarAffinePhaseExactConstraintsDec28.olean && test -f ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.olean && test -f ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4.olean;then run_stage ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2 H3-FBFC-Original-Broad-Exact-Affine-ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2-Strict-Type-Independent-K-Dec29R5.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_broad_scalar_certificate_from_exact_affine_phase || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2;fi
if test -f H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.olean && test -f ActualOriginalBroadScalarCertificateFromExactAffinePhaseDec28R2.actual-K-accepted;then run_stage ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28 H3-FBFC-Original-Broad-Exact-Affine-ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28-Strict-Type-Independent-K-Dec29R5.tar.xz RectangularH3.Backwards107.YearEnd.exact_broad_paid_original_phase_window_iff_all_actual_numeric_and_scalar_checks RectangularH3.Backwards107.YearEnd.every_original_broad_paid_middle_rank_has_exact_native_scalar_certificate || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28;fi
if test -f PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28.olean;then run_stage PureOriginalD0FourCertificateExactLiteralDataHeaderDec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourCertificateExactLiteralDataHeaderDec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate.point H3PureOriginalZeroDFourFrameAlternativeDec28.FourCertificate.valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourCertificateExactLiteralDataHeaderDec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk0_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk1_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk2_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk3_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk4_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk5_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk6_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk7_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk8_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk9_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk10_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk11_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk12_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk13_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk14_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk15_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk16_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk17_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk18_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk19_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29;fi
if test -f PureOriginalD0FourCertificateExactLiteralDataHeaderDec29.actual-K-accepted;then run_stage PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29 H3-FBFC-U5-Original-D0-Pure-Split-PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk20_valid H3PureOriginalZeroDFourFrameAlternativeDec28.certificateChunk21_valid || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29;fi
if test -f PureOriginalD0FourReceiptExactLiteralChunks00To03Dec29.actual-K-accepted && test -f PureOriginalD0FourReceiptExactLiteralChunks04To07Dec29.actual-K-accepted && test -f PureOriginalD0FourReceiptExactLiteralChunks08To11Dec29.actual-K-accepted && test -f PureOriginalD0FourReceiptExactLiteralChunks12To15Dec29.actual-K-accepted && test -f PureOriginalD0FourReceiptExactLiteralChunks16To19Dec29.actual-K-accepted && test -f PureOriginalD0FourReceiptExactLiteralChunks20To21Dec29.actual-K-accepted;then run_stage PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28 H3-FBFC-U5-Original-D0-Pure-Split-PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28-Strict-Type-Independent-K-Dec29R5.tar.xz H3PureOriginalZeroDFourFrameAlternativeDec28.allGenuinelyNewNarrowFourAlternativesPayTheExactNumericReceipts H3PureOriginalZeroDFourFrameAlternativeDec28.eachGenuinelyNewNarrowFourAlternativePaysExactNumericReceipts || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28;fi
if test -f PureOriginalFiniteExactTaggedQuotientRunSoundnessDec28.olean && test -f ActualOriginalFiniteRankPointAndWholePaidFlexPhaseIntoExactGridDec29.olean && test -f ActualOriginalFiniteFlexPaidSubintervalExactNativePhysicalReadyDec28.actual-K-accepted && test -f ActualOriginalCrossRangeExactEnoughFinitePhaseIntoExistingTrueGridDec29.actual-K-accepted && test -f ActualOriginalBroadPaidAffineWindowExactNativeScalarDec28.actual-K-accepted;then run_stage ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29 H3-FBFC-Exact-Three-Geometry-Tagged-Run-Cover-ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29-Strict-Type-Independent-K-Dec29R5.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_finite_paid_run_sound_for_each_true_rank_phase_dec29 RectangularH3.Backwards107.YearEnd.actual_original_all_true_rank_points_in_checked_offset_and_paid_run_cover_dec29 RectangularH3.Backwards107.YearEnd.actual_original_rank_point_from_exact_offset_and_geometry_run_cover_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFiniteThreeGeometryTagsAndExactOffsetRunCoverDec29;fi
printf 'EXACT_ENOUGH_BROAD_COVER_SPLIT_R5_NEW_ACTUAL_K_TOTAL '; find . -maxdepth 1 -name '*.actual-K-accepted' | wc -l
