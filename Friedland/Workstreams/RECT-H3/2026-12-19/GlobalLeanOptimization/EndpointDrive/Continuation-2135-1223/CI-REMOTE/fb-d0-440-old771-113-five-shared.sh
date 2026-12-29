#!/usr/bin/env bash
# Only the two actually observed R6 unaccepted source diagnostics and their two skipped units. All 53 accepted old raw inputs immutable restore-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fb-d0-440-old771-113-five-shared'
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
awk '/^MemAvailable:/{seen=1; if($2<7000000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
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
    "commit": "52a87858dc28db431a497854c5bb508b8ce75dae",
    "file": "161951874382-H3-FBFC-U5-Original-D0-Pure-Split-PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28-Strict-Type-Independent-K-Dec29R7.tar.xz.b64.txt",
    "sha": "2ca14debd728ed7c6bffa63f0a9293e54a0f0f9b85386640d423a90ca7f5443f",
    "members": 18,
    "sums": "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.SHA256SUMS",
    "accept": "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.acceptance.log",
    "marker": "std3; independent_K; no_cut",
    "raw": {
      "PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28.olean": "5633ac3490a5c6ff1b67bec08855bf23559a1f20fb4587c228932cbd97746da1"
    },
    "source": {}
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

run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo || return 1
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
# Source-only hook for finite shared hydration: run only after actual literal440/UWC are load-only K receipts.
# This must be concatenated after caller's run_stage and emit_verified_return definitions.
u5_four_flow_data_440() {
  local U5SEL=U5ExactOriginalFourFlowAndFreeDataSelectedDec29
  local U5ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
  export U5ROOT
  cat > U5exact440DataTransport.json <<'U5_META'
{
  "archive": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz",
  "archive_bytes": 3130632,
  "archive_sha256": "2714778afba6adeac563bff5bbc70bdb61d07185a0d0d65bf0bf42a844dec001",
  "parts": [
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part00.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "5dbe65e58115baab86492c479840331fb5a166df0ea2e31d9614dfa39d871d08",
      "text_bytes": 666669,
      "text_sha256": "c6bf8c98889d2f4ebf056fb71d42d8d0fb3e2b501ec1688efa2783f57314ea80"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part01.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "18a5f2c4c427afc8695f0f9e4351d17f0db01ed2f3a7fcb8103c0f78d9d49163",
      "text_bytes": 666669,
      "text_sha256": "6b6d7ee8a5e6f8a955dcacde84c6518ee5ccc8859fa5cca2a09a25d4ef0c7c1b"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part02.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "2a2da48663b160b0bb6bc6b7afece9916a1712b3d06c56cb227f17a7a7f16cce",
      "text_bytes": 666669,
      "text_sha256": "a4093d77f06a71d599a9b6201c58535de85fb82c8e7345d525fa3ed520ced2b0"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part03.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "5ec1ccce71aa85d5fbbc2d5ff2142a727145e3ce6e46fa080dc2a2a6b95bde60",
      "text_bytes": 666669,
      "text_sha256": "6f6775e77fd2a714a1f793b1bb193a5865084bf2ccaada9f53a3756efe145866"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part04.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "2b93dcbdcd7890303d531650066365633c93bec6f5db11ab9b477f516559c838",
      "text_bytes": 666669,
      "text_sha256": "53c3ef5922cf0cb1c4663875be1ebe69c72a724f6f3758da3472174f8e235afc"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part05.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "c60d51f7d6edbbbb320e1d00ecc464e3f8d8eec47b7ee6972a0c34e811cdfb2b",
      "text_bytes": 666669,
      "text_sha256": "fb9e74acde99c12693a463c9329ab887f780ea659b1dad5ced7ce9c76f36542f"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part06.b64.txt",
      "raw_bytes": 130632,
      "raw_sha256": "ddddd5ed88481635e527681f395d88298e769f03b220b7bede618dbf7381ac78",
      "text_bytes": 174177,
      "text_sha256": "f1ca1f8efbf1dddb26ca21888b28496f329aa5cf3a57754380f1d3ecb1eac52b"
    }
  ],
  "Git_data_commit": "SAME_AS_VERIFIED_CAPSULE_COMMIT",
  "prior_UWC_raw": "9a5f0a92ddcea9aed3b4e8410528ff16537662dfd7f3824ed39373ef8d1499b2",
  "prior_pure_base_raw": "373f1b2e6420ac49b499b127001887c74524b7ba978e73de0fe34bd9eca68b5d",
  "prior_literal440_raw": "5633ac3490a5c6ff1b67bec08855bf23559a1f20fb4587c228932cbd97746da1",
  "status": "source only; runner inactive until exact original 440 table actually K accepted"
}
U5_META
  # Only exact K receipts of the real phase arrays and the literal440 are admitted.
  python3 - <<'U5_PRIOR' || return 1
import hashlib,pathlib,os,json
m=json.load(open('U5exact440DataTransport.json'))
for mod,key in [
 ('ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29','prior_UWC_raw'),
 ('PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28','prior_pure_base_raw'),
 ('PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28','prior_literal440_raw')]:
 expected=m[key];assert len(expected)==64 and all(x in '0123456789abcdef' for x in expected),key
 p=next((pathlib.Path(q)/(mod+'.olean') for q in os.environ['LEAN_PATH'].split(':') if (pathlib.Path(q)/(mod+'.olean')).is_file()),None)
 assert p and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==expected,(mod,expected)
 print('U5 440 actual exact accepted load-only',mod,expected)
U5_PRIOR
  python3 - <<'U5_TRANSPORT' | tee U5exact440DataTransport.log || return 1
import json,pathlib,hashlib,base64,os,subprocess,tarfile
m=json.load(open('U5exact440DataTransport.json'));H=lambda d:hashlib.sha256(d).hexdigest()
commit=os.environ['CAPSULE_COMMIT'] if m['Git_data_commit']=='SAME_AS_VERIFIED_CAPSULE_COMMIT' else m['Git_data_commit'];assert len(commit)==40 and all(x in '0123456789abcdef' for x in commit)
dest=pathlib.Path('u5-original-four-data-selected');dest.mkdir()
parts=[]
for x in m['parts']:
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+os.environ['U5ROOT']+'/'+x['path']
 p=dest/x['path'];subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
 t=p.read_bytes();assert len(t)==x['text_bytes'] and H(t)==x['text_sha256'],p
 d=base64.b64decode(t.strip(),validate=True);assert len(d)==x['raw_bytes'] and H(d)==x['raw_sha256']
 parts.append(d)
d=b''.join(parts);assert len(d)==m['archive_bytes'] and H(d)==m['archive_sha256']
p=dest/m['archive'];p.write_bytes(d)
with tarfile.open(p) as z:
 for x in z:
  q=pathlib.PurePosixPath(x.name);assert not q.is_absolute() and '..' not in q.parts and (x.isfile() or x.isdir()),q
 z.extractall(dest,filter='data')
subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=dest,check=True)
r=json.load(open(dest/'raw-providers-pinned.json'));assert len(r['raw_members'])==6
for x in r['raw_members']:
 p=dest/'raw'/x['file'];assert len(p.read_bytes())==x['bytes'] and H(p.read_bytes())==x['sha256'],p
 print('U5 original physical provider',x['module'],x['sha256'])
(dest/'raw-exact-absolute-paths.txt').write_text(''.join(str((dest/line).resolve())+'\n' for line in (dest/'raw-providers-relative.txt').read_text().splitlines()))
print('U5 6 exact original raw provider members; old geometry not imported')
U5_TRANSPORT
  local Q="$PWD/u5-original-four-data-selected"
  test ! -f "$U5SEL.olean" || return 1
  if ! /usr/bin/time -f 'selector_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.selector.metrics" timeout 180 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$Q/ReplayOnlyExactOriginalFourFlowAndFreeDataDeclarationsDec29.lean" "$Q/base-actual-accepted-original-UWC.txt" "$Q/raw-exact-absolute-paths.txt" "$Q/requested-exact-original-numeric-declarations.txt" "$PWD/$U5SEL.olean" > "$U5SEL.selector.log" 2>&1; then
    cat "$U5SEL.selector.metrics" "$U5SEL.selector.log"; return 1
  fi
  # All actual original selected requested types/bodies were compared inside doCheck=true runner.
  python3 - <<'U5_FINAL_EXACT' || return 1
import pathlib,re
q=pathlib.Path('u5-original-four-data-selected')
expected=set((q/'requested-exact-original-numeric-declarations.txt').read_text().splitlines());assert len(expected)==11
log=pathlib.Path('U5ExactOriginalFourFlowAndFreeDataSelectedDec29.selector.log').read_text()
actual=re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',log,re.M)
assert len(actual)==len(expected) and set(actual)==expected
selected=set(re.findall(r'^SELECTED_ORIGINAL (\S+)$',(q/'actual-numeric-closure-names-only.log').read_text(),re.M))
new=set(re.findall(r'^ACTUAL_DO_CHECK_ORIGINAL (\S+) ',log,re.M));assert len(selected)==22 and new<=selected and len(new)>0
assert not re.search(r'(^|\s)(error:|warning:|PANIC|sorryAx)',log)
print('U5 exact targets',len(actual),'new original kernel checked declarations',len(new),'known original raw closure',len(selected))
U5_FINAL_EXACT
  if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.kernel.metrics" timeout 180 leanchecker -v "$U5SEL" > "$U5SEL.kernel.log" 2>&1;then
    cat "$U5SEL.kernel.metrics" "$U5SEL.kernel.log";rm -f "$U5SEL.olean";return 1
  fi
  grep -Fx "replaying $U5SEL" "$U5SEL.kernel.log" || return 1
  if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$U5SEL.kernel.log";then return 1;fi
  local TARGETS="$Q/requested-exact-original-numeric-declarations.txt"
  {
    echo "import $U5SEL"
    while read -r n; do printf '#print axioms %s\n' "$n"; done < "$TARGETS"
  } > "Audit$U5SEL.lean"
  if ! /usr/bin/time -f 'raw_exact_named_axioms_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true "Audit$U5SEL.lean" > "$U5SEL.type-axioms.log" 2>&1;then return 1;fi
  mapfile -t u5targets < "$TARGETS"
  python3 audit-standard-named.py "$U5SEL.type-axioms.log" "${u5targets[@]}" || return 1
  printf 'U5 ORIGINAL 11 EXACT RAW TYPES/BODIES DO_CHECK STD3 INDEPENDENT_K; no Grid claim; raw=%s\n' "$(sha256sum "$U5SEL.olean"|awk '{print $1}')" | tee "$U5SEL.acceptance.log"
  cat "$U5SEL.selector.metrics" "$U5SEL.type.metrics" "$U5SEL.kernel.metrics"
  local A=H3-FB-D0-U5-Actual-Original-440-Selected-Scalar-Data-11-Exact-Raw-Types-Bodies-Independent-K-Dec29.tar.xz
  (
   local stage="$PWD/u5-selected-four-data-actual-receipt";mkdir "$stage"
   cp "$U5SEL.olean" "$U5SEL.selector.log" "$U5SEL.selector.metrics" "$U5SEL.kernel.log" "$U5SEL.kernel.metrics" "$U5SEL.type-axioms.log" "$U5SEL.type-axioms.json" "$U5SEL.type.metrics" "$U5SEL.acceptance.log" "Audit$U5SEL.lean" U5exact440DataTransport.{json,log} "$stage/"
   cp "$Q/ReplayOnlyExactOriginalFourFlowAndFreeDataDeclarationsDec29.lean" "$Q/raw-providers-pinned.json" "$Q/requested-exact-original-numeric-declarations.txt" "$stage/"
   cd "$stage";sha256sum * > SHA256SUMS;sha256sum -c SHA256SUMS;tar -cJf "../$A" *
  ) || return 1
  emit_verified_return "$A" "$A" || return 1
  touch "$U5SEL.actual-K-accepted"
  local names=(
    U5ActualZeroBaselineOriginalFourFlowAndFreeFrameDataOnlyDec29
    U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29
    U5EveryAdditionalNarrowD0FourFrameNumericPointPaysExactOriginalFreeScopeDec29
  )
  for n in "${names[@]}"; do cp "$Q/$n.lean" "$Q/Audit$n.lean" .; done
  run_stage "${names[0]}" "H3-FB-D0-U5-Original-Four-Frame-Data-Only-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.actualZeroBaselineDegreeFloorAndCapDec28 RectangularH3.V24Central.zeroBaselineOriginalFourDataDec28 || return 1
  test -f "${names[0]}.actual-K-accepted" || return 1
  run_stage "${names[1]}" "H3-FB-D0-U5-Actual-Four-Frame-Data-From-Same-Numeric-Phase-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.actualZeroFourDataFromFixedOriginalNumericPhaseDec29 || return 1
  test -f "${names[1]}.actual-K-accepted" || return 1
  run_stage "${names[2]}" "H3-FB-D0-U5-440-Exact-Original-Free-Scope-Receipts-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.every_new_narrow_D0_four_frame_numeric_point_pays_original_scopeFree48_dec29 || return 1
}

# Source-only hook: use existing finite runner's exact hydration and already
# defined run_stage / emit_verified_return. Never launch alone. Requires
# independent K actual 440 aggregate receipt (must replace both placeholders).
u5_old_771_113_pure() {
  cat > U5old771_113SourcePins.json <<'U5_META'
{
  "archive": "H3-FB-D0-771-OldFree-And-113-OldSlice-Exact-Stored-Receipts-12-Pure-Units-SOURCE-ONLY-Dec29.tar.xz",
  "archive_bytes": 23816,
  "archive_sha256": "296047e668f870aa457df259f04b291020d93035be393873e60a6ca86f24f2af",
  "text_name": "H3-FB-D0-771-OldFree-And-113-OldSlice-Exact-Stored-Receipts-12-Pure-Units-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
  "text_bytes": 31757,
  "text_sha256": "e9796bbea4855ebe9c6bf549277c9ca5df1d5e47b39f0cde8fc2a718045bdc9c",
  "data_commit": "SAME_AS_VERIFIED_CAPSULE_COMMIT",
  "prior_aggregate_raw": "5633ac3490a5c6ff1b67bec08855bf23559a1f20fb4587c228932cbd97746da1",
  "prior_header_raw": "c5be45fdce0a26273ba3b2eba8f5c21d4bb347bd99bea09cfb27031bfdbe6116",
  "prior_base_raw": "373f1b2e6420ac49b499b127001887c74524b7ba978e73de0fe34bd9eca68b5d",
  "source_units": 12,
  "status": "SOURCE ONLY hook inactive until actual 440 aggregate exact K; same existing finite hydration only"
}
U5_META
  python3 - <<'U5_FETCH' | tee U5old771_113ExactSourceAndActualPrerequisites.log || return 1
import hashlib,pathlib,os,json,subprocess,base64,tarfile
m=json.load(open('U5old771_113SourcePins.json')); H=lambda d:hashlib.sha256(d).hexdigest()
paths=[pathlib.Path(p) for p in os.environ['LEAN_PATH'].split(':')]
for n,k in [
 ('PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28','prior_aggregate_raw'),
 ('PureOriginalD0FourCertificateExactLiteralDataHeaderDec29','prior_header_raw'),
 ('PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28','prior_base_raw')
]:
 h=m[k];assert len(h)==64 and all(c in '0123456789abcdef' for c in h),k
 p=next((x/(n+'.olean') for x in paths if (x/(n+'.olean')).is_file()),None)
 assert p is not None and H(p.read_bytes())==h,n
 print('ACTUAL_EXACT_D0_OLD_RECEIPT_REQUIRED_K_RAW',n,h)
commit=os.environ['CAPSULE_COMMIT'] if m['data_commit']=='SAME_AS_VERIFIED_CAPSULE_COMMIT' else m['data_commit'];assert len(commit)==40 and all(c in '0123456789abcdef' for c in commit)
path='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'+m['text_name']
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+path
dest=pathlib.Path('u5-old771-113-exact-pure-source');dest.mkdir()
p=dest/m['text_name'];subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
t=p.read_bytes();assert len(t)==m['text_bytes'] and H(t)==m['text_sha256']
raw=base64.b64decode(t.strip(),validate=True);assert len(raw)==m['archive_bytes'] and H(raw)==m['archive_sha256']
p=dest/m['archive'];p.write_bytes(raw)
with tarfile.open(p) as z:
 for item in z:
  q=pathlib.PurePosixPath(item.name);assert not q.is_absolute() and '..' not in q.parts and (item.isfile() or item.isdir()),q
 z.extractall(dest,filter='data')
subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=dest,check=True)
plan=json.load(open(dest/'new-stage-plan.json'));assert len(plan)==12 and len({x['module'] for x in plan})==12
for x in plan:
 for n,key in [(x['module'],'source_sha256'),('Audit'+x['module'],'audit_sha256')]:
  p=dest/'new-source'/(n+'.lean');b=p.read_bytes()
  assert H(b)==x[key] and not pathlib.Path(p.name).exists(),n
  pathlib.Path(p.name).write_bytes(b)
print('ACTUAL_EXACT_U5_OLD771_113_STORED_SOURCE_BYTES',len(plan),H(raw))
U5_FETCH
  local accepted=0 total=0 n archive ok
  while IFS= read -r n; do
    total=$((total+1))
    ok=1
    while IFS= read -r parent; do
      if [[ -z "$parent" ]]; then continue; fi
      if [[ "$parent" == PureOriginalD0FourCertificateExactLiteralDataHeaderDec29 ]]; then
        # Exact immutable header raw checked prior to any stage.
        test -s "$parent.olean" || ok=0
      elif [[ "$parent" == Mathlib.Data.Nat.Basic ]]; then
        # Only an actual facet covered by the caller's exact pinned 2601
        # closure is admitted, never a separate unpinned standard input.
        grep -q $'\tMathlib/Data/Nat/Basic.olean$' complete-2601-proof-facets-pins.tsv || ok=0
      else
        test -f "$parent.actual-K-accepted" || ok=0
      fi
    done < <(python3 -c 'import json,sys; p=json.load(open("u5-old771-113-exact-pure-source/new-stage-plan.json")); print("\n".join(next(x["requires_prior_new_K"] for x in p if x["module"]==sys.argv[1])))' "$n")
    if [ "$ok" -ne 1 ];then echo "SKIP_DEPENDENT_NO_ACTUAL_K $n";continue;fi
    archive="H3-FB-D0-Old771-113-$n-Strict-Type-Independent-K-Dec29.tar.xz"
    local -a expected
    mapfile -t expected < <(python3 -c 'import json,sys; p=json.load(open("u5-old771-113-exact-pure-source/new-stage-plan.json")); print("\n".join(next(x["expected_named_axiom_outputs"] for x in p if x["module"]==sys.argv[1])))' "$n")
    if run_stage "$n" "$archive" "${expected[@]}";then accepted=$((accepted+1));else rm -f "$n.olean";fi
  done < <(python3 -c 'import json; print("\n".join(x["module"] for x in json.load(open("u5-old771-113-exact-pure-source/new-stage-plan.json"))))')
  printf 'U5_ORIGINAL_OLD771_SLICE113_PURE_ACTUAL_K_TOTAL %d %d\n' "$accepted" "$total"
  test "$total" = 12 && test "$accepted" = "$total"
}

test ! -e "PureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean"
cat > 'PureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean' <<'U5_EXACT_SOURCE'
import PureOriginalFlexFinitePhaseEndpointCheckerDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace H3PureFiveOldD0SwappedFlexDec29

def oldSwappedD0Points:List (Nat×Nat×Nat×Nat):=[
 (25,30,59,396),
 (25,26,56,347),
 (27,28,60,402),
 (27,30,62,430),
 (29,30,64,461)]

/-- The five old stored original points are not replaced by new ranks.
The receiver uses the genuinely swapped first and second axes. -/
def swappedNumericReceipt (a b c r:Nat):Prop:=
 let m:=r/b
 let u:=r%b
 let D:=2*m-a
 let t:=c-(a+b-2)
 4≤b ∧ u<b ∧ D+1≤m ∧ a=2*m-D ∧ c=b+a-2+t ∧
 r=b*m+u ∧ Ready b t D u m

instance (a b c r:Nat):Decidable (swappedNumericReceipt a b c r):=by
 unfold swappedNumericReceipt
 dsimp only
 infer_instance

def swappedCheck (q:Nat×Nat×Nat×Nat):Bool:=
 decide (swappedNumericReceipt q.1 q.2.1 q.2.2.1 q.2.2.2)

set_option maxHeartbeats 10000000 in
theorem all_five_old_actual_swapped_Flex_numeric_receipts_checked:oldSwappedD0Points.all swappedCheck=true:=by decide +kernel

theorem every_actual_old_swapped_D0_point_has_exact_numeric_Flex_readiness
 (a b c r:Nat)(h:(a,b,c,r)∈oldSwappedD0Points):swappedNumericReceipt a b c r:=by
 exact of_decide_eq_true (List.all_eq_true.mp all_five_old_actual_swapped_Flex_numeric_receipts_checked (a,b,c,r) h)

end H3PureFiveOldD0SwappedFlexDec29
#print axioms H3PureFiveOldD0SwappedFlexDec29.all_five_old_actual_swapped_Flex_numeric_receipts_checked
#print axioms H3PureFiveOldD0SwappedFlexDec29.every_actual_old_swapped_D0_point_has_exact_numeric_Flex_readiness
U5_EXACT_SOURCE
printf '%s  %s\n' '69b594c4e138949fdcf9f19430404484ce2ecac16e34da3cbcd81bca66c9ea67' 'PureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean' | sha256sum -c -
test ! -e "AuditPureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean"
cat > 'AuditPureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean' <<'U5_EXACT_SOURCE'
import PureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29
namespace H3PureFiveOldD0SwappedFlexDec29
example : oldSwappedD0Points.all swappedCheck=true:=all_five_old_actual_swapped_Flex_numeric_receipts_checked
example (a b c r:Nat)(h:(a,b,c,r)∈oldSwappedD0Points):swappedNumericReceipt a b c r:=
 every_actual_old_swapped_D0_point_has_exact_numeric_Flex_readiness a b c r h
end H3PureFiveOldD0SwappedFlexDec29
#print axioms H3PureFiveOldD0SwappedFlexDec29.all_five_old_actual_swapped_Flex_numeric_receipts_checked
#print axioms H3PureFiveOldD0SwappedFlexDec29.every_actual_old_swapped_D0_point_has_exact_numeric_Flex_readiness
U5_EXACT_SOURCE
printf '%s  %s\n' '7a0eed3c89a781a1630e51d12012fdd0e6de4853fcea80a48ebf980c1a9150b7' 'AuditPureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29.lean' | sha256sum -c -
test ! -e "U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean"
cat > 'U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' <<'U5_EXACT_SOURCE'
import U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29
import PureAll771OldFreeD0PointReceiptsFromSameOriginalFourFrameNumericCheckDec29
open RectangularH3 RectangularH3.Backwards107
open H3PureOriginalZeroDFourFrameAlternativeDec28
namespace RectangularH3.V24Central

/-- The old direct FreeTest48 hits need no new geometry: the same actual
original four-data receiver certifies all of them on their own rank. -/
theorem every_old_free_D0_point_pays_original_scopeFree48_dec29
 (a t u m:Nat)(p:(a,t,u,m)∈actualOldFreeD0Points)
 (hr:expected a (2*m) (L a (2*m)+t)=a*m+u):
 scopeFree48 a (2*m) (L a (2*m)+t) :=
 actualZeroFourDataFromFixedOriginalNumericPhaseDec29 a t u m
   (each_old_free_D0_point_pays_same_original_numeric_four_frame_receipts a t u m p) hr

end RectangularH3.V24Central
#print axioms RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29
U5_EXACT_SOURCE
printf '%s  %s\n' '6e72c8e66f2dbc2f12a65ac5c3b3b31d911df005d7de98d0d1f1e35445b7c2d8' 'U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' | sha256sum -c -
test ! -e "AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean"
cat > 'AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' <<'U5_EXACT_SOURCE'
import U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29
open RectangularH3 RectangularH3.Backwards107
open H3PureOriginalZeroDFourFrameAlternativeDec28
namespace RectangularH3.V24Central
example (a t u m:Nat)(p:(a,t,u,m)∈actualOldFreeD0Points)
 (hr:expected a (2*m) (L a (2*m)+t)=a*m+u):
 scopeFree48 a (2*m) (L a (2*m)+t):=
 every_old_free_D0_point_pays_original_scopeFree48_dec29 a t u m p hr
end RectangularH3.V24Central
#print axioms RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29
U5_EXACT_SOURCE
printf '%s  %s\n' '62f4129cc0710979482e61e0d033d811a8226580328cfc0b6d63fdf35ee34519' 'AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' | sha256sum -c -


# Distinct independent branches. An unrelated actual diagnostic must never
# hide early accepted return archives of the other branch.
u5_four_flow_data_440 || echo U5_440_DATA_CHAIN_UNACCEPTED
u5_old_771_113_pure || echo U5_OLD771_113_PURE_CHAIN_PARTIAL
echo 'aa08a3efdc8bc08a78db7264c255a5d60794bcb508127b21e934c0a79f38d9a2  PureOriginalFlexFinitePhaseEndpointCheckerDec28.olean' | sha256sum -c -
run_stage PureFiveOldD0TransposedOriginalFlexEndpointsHaveTheSameExactNumericReadinessDec29 H3-FB-D0-OldFive-Swapped-Flex-Pure-Actual-Numeric-Receipts-Strict-K-Dec29.tar.xz H3PureFiveOldD0SwappedFlexDec29.all_five_old_actual_swapped_Flex_numeric_receipts_checked H3PureFiveOldD0SwappedFlexDec29.every_actual_old_swapped_D0_point_has_exact_numeric_Flex_readiness || echo U5_FIVE_SWAPPED_PURE_UNACCEPTED
if test -f U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29.actual-K-accepted && test -f PureAll771OldFreeD0PointReceiptsFromSameOriginalFourFrameNumericCheckDec29.actual-K-accepted; then
  run_stage U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29 H3-FB-D0-Old771-Exact-Original-Free-Scope-Receipts-Strict-K-Dec29.tar.xz RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29 || echo U5_OLD771_ACTUAL_SCOPE_UNACCEPTED
else
  echo SKIP_DEPENDENT_NO_ACTUAL_K U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29
fi
accepted=$(find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l)
printf 'U5_SHARED_FINITE_440_771_113_FIVE_NEW_ACTUAL_K_TOTAL %s 18\n' "$accepted"
test "$accepted" = 18
