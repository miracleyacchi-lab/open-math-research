#!/usr/bin/env bash
# Original finite owner four-array integral endpoint interpolation and actual Flex40 readiness.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-native-finite-nine-actual-ready-r1'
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
    }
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
    }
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
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f"
    }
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
      "complete-2601-proof-facets-pins.tsv": "29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c"
    }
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
    }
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


cat > ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.lean <<'NEW_NATIVE_0_LEAN'
import FBFCActualOriginalCoreDefinitionsSelectedDec28
import H3OriginalRankTopPhaseAffineNumericWindowDec28R5
import H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
namespace RectangularH3.Backwards107.YearEnd

/-- The phase arithmetic is attached to the exact original expected
    (Nat.ceilDiv), exact rank-top successor and deficit, not a separately
    introduced rank formula or rounded floating-point sample. -/
theorem actual_original_expected_ranktop_large_deficit_iff_affine_phase
 (a t D u m:Nat)(ha:4≤a)(hm:D+1≤m):
 PhaseRankCore a t D u m ↔
 let b:=2*m-D
 let c:=L a b+t
 expected a b c=a*m+u ∧ expected a b c<expected a b (c+1) ∧ 3*b<deficit a b c:=by
 let b:=2*m-D
 let c:=L a b+t
 let r:=a*m+u
 let den:=L a b+c
 change PhaseRankCore a t D u m ↔ expected a b c=r ∧ expected a b c<expected a b (c+1) ∧ 3*b<deficit a b c
 have hd:D≤2*m:=by omega
 have hab:2≤a+b:=by omega
 have bd:(b:Int)=phaseB D m:=by
   change (((2*m-D):Nat):Int)=_
   simp [phaseB,Int.ofNat_sub hd]
 have cd:(c:Int)=phaseC a t D m:=by
   have c0:(c:Int)=(a:Int)+b-2+t:=by
     change (((a+b-2+t):Nat):Int)=_
     simp only [Int.natCast_add,Int.ofNat_sub hab]
   rw [c0,bd]
   unfold phaseB phaseC
   ring
 have rd:(r:Int)=phaseR a u m:=by simp [r,phaseR]
 have de:(den:Int)=phaseDenom a t D m:=by
   have e0:(den:Int)=(a:Int)+b+c-2:=by
     change (((a+b-2+c):Nat):Int)=_
     rw [Int.natCast_add,Int.ofNat_sub hab,Int.natCast_add]
     omega
   rw [e0,bd,cd]
   exact phase_exact_original_denominator a t D m
 have sig:((r*den:Nat):Int)-((a*b*c:Nat):Int)=phaseSlack a t D u m:=by
   simp only [Int.natCast_mul,rd,de,bd,cd]
   exact phase_exact_original_signed_slack a t D u m
 have eff:((a*b:Nat):Int)-(r:Int)=phaseDeficit a D u m:=by
   simp only [Int.natCast_mul,bd,rd]
   exact phase_exact_original_deficit a D u m
 have dp:0<den:=by
   change 0<a+b-2+c
   omega
 have p:=original_ceil_and_rank_top_iff_exact_signed_slack_window (X:=a*b*c) (Y:=den) (gain:=a*b) (R:=r) dp
 have ee(x:Nat):expected a b x=(a*b*x+(L a b+x)-1)/(L a b+x):=by
   unfold expected L
   rw [show a+b+x-2=a+b-2+x by omega,Nat.ceilDiv_eq_add_pred_div]
 have e1:expected a b (c+1)=(a*b*c+a*b+den)/(den+1):=by
   rw [ee (c+1)]
   rw [show L a b+(c+1)=den+1 by dsimp [den];omega,Nat.mul_add,Nat.mul_one]
   rw [show a*b*c+a*b+(den+1)-1=a*b*c+a*b+den by omega]
 constructor
 · intro q
   have hq:=(phase_rank_core_iff_actual_slack_deficit a t D u m).mp q
   have hp := p.mpr (by dsimp only; rw [sig,de,eff]; exact ⟨hq.1,hq.2.2.1,hq.2.2.2.1⟩)
   have e0:expected a b c=r:=(ee c).trans hp.1
   have bq:3*(b:Int)<((a*b:Nat):Int)-(r:Int):=by
     rw [bd,eff]
     exact hq.2.2.2.2
   refine ⟨e0,?_,?_⟩
   · rw [e0,e1]
     exact hp.2
   · unfold deficit
     rw [e0]
     omega
 · rintro ⟨eq,next,large⟩
   have hp:((a*b*c+den-1)/den=r ∧ r<(a*b*c+a*b+den)/(den+1)):=by
     refine ⟨(ee c).symm.trans eq,?_⟩
     rw [←e1,←eq]
     exact next
   have hs:=p.mp hp
   dsimp only at hs
   rw [sig,de,eff] at hs
   have E:3*b<a*b-r:=by
     unfold deficit at large
     rw [eq] at large
     exact large
   have Eint:3*(b:Int)<((a*b:Nat):Int)-(r:Int):=by omega
   rw [bd,eff] at Eint
   have dpint:0<phaseDenom a t D m:=by rw [←de];omega
   exact (phase_rank_core_iff_actual_slack_deficit a t D u m).mpr
     ⟨hs.1,dpint,hs.2.1,hs.2.2,Eint⟩

theorem actual_original_expected_ranktop_large_deficit_from_affine_phase
 (a t D u m:Nat)(ha:4≤a)(hm:D+1≤m)(q:PhaseRankCore a t D u m):
 let b:=2*m-D
 let c:=L a b+t
 expected a b c=a*m+u ∧ expected a b c<expected a b (c+1) ∧ 3*b<deficit a b c :=
 (actual_original_expected_ranktop_large_deficit_iff_affine_phase a t D u m ha hm).mp q

/-- Every actual original rank top in this branch has its exact Euclidean
    owner phase. The half-width inequality is separately supplied from original
    volume, not assumed for all ranks without proof. -/
theorem actual_original_true_ranktop_has_exact_Euclidean_owner_phase
 (a b c r:Nat)(ha:4≤a)(hL:L a b≤c)(eq:expected a b c=r)
 (next:r<expected a b (c+1))(large:3*b<a*b-r)(half:b≤2*(r/a)):
 let m:=r/a
 let u:=r%a
 let D:=2*m-b
 let t:=c-L a b
 b=2*m-D∧c=L a b+t∧r=a*m+u∧u<a∧D+1≤m∧PhaseRankCore a t D u m:=by
 let m:=r/a
 let u:=r%a
 let D:=2*m-b
 let t:=c-L a b
 change b=2*m-D∧c=L a b+t∧r=a*m+u∧u<a∧D+1≤m∧PhaseRankCore a t D u m
 have ap:0<a:=by omega
 have ab:r<a*b:=by omega
 have mb:m<b:=by
   change r/a<b
   exact (Nat.div_lt_iff_lt_mul ap).mpr (by rwa [Nat.mul_comm b a])
 have hr:r=a*m+u:=by dsimp [m,u]; exact (Nat.div_add_mod r a).symm
 have bu:b=2*m-D:=by dsimp [D];change b≤2*m at half;omega
 have cu:c=L a b+t:=by dsimp [t];omega
 have hu:u<a:=Nat.mod_lt r ap
 have hD:D+1≤m:=by dsimp [D];omega
 have hq:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u∧
     expected a (2*m-D) (L a (2*m-D)+t)<expected a (2*m-D) (L a (2*m-D)+t+1)∧
     3*(2*m-D)<deficit a (2*m-D) (L a (2*m-D)+t):=by
   rw [←bu,←cu,←hr]
   refine ⟨eq,?_,?_⟩
   · rwa [eq]
   · unfold deficit
     rwa [eq]
 exact ⟨bu,cu,hr,hu,hD,(actual_original_expected_ranktop_large_deficit_iff_affine_phase a t D u m ha hD).mpr hq⟩

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_iff_affine_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_from_affine_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_true_ranktop_has_exact_Euclidean_owner_phase
NEW_NATIVE_0_LEAN
printf '%s  %s\n' 'b68d80c25b577d189f10385a99722d9509be6ccd2df7c659483d780fe5af8dec' 'ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.lean'|sha256sum -c -
cat > AuditActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.lean <<'NEW_NATIVE_0_AUD'
import ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m:Nat)(ha:4≤a)(hm:D+1≤m):
 PhaseRankCore a t D u m ↔
 let b:=2*m-D
 let c:=L a b+t
 expected a b c=a*m+u ∧ expected a b c<expected a b (c+1) ∧ 3*b<deficit a b c :=
  @actual_original_expected_ranktop_large_deficit_iff_affine_phase a t D u m ha hm

example
 (a t D u m:Nat)(ha:4≤a)(hm:D+1≤m)(q:PhaseRankCore a t D u m):
 let b:=2*m-D
 let c:=L a b+t
 expected a b c=a*m+u ∧ expected a b c<expected a b (c+1) ∧ 3*b<deficit a b c :=
  @actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m ha hm q

example
 (a b c r:Nat)(ha:4≤a)(hL:L a b≤c)(eq:expected a b c=r)
 (next:r<expected a b (c+1))(large:3*b<a*b-r)(half:b≤2*(r/a)):
 let m:=r/a
 let u:=r%a
 let D:=2*m-b
 let t:=c-L a b
 b=2*m-D∧c=L a b+t∧r=a*m+u∧u<a∧D+1≤m∧PhaseRankCore a t D u m :=
  @actual_original_true_ranktop_has_exact_Euclidean_owner_phase a b c r ha hL eq next large half

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_iff_affine_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_from_affine_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_true_ranktop_has_exact_Euclidean_owner_phase
NEW_NATIVE_0_AUD
printf '%s  %s\n' 'f6472b93c4c2febed62174a4db149dff04f1e6e08d5d18e8b709c97aaf356a0d' 'AuditActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.lean'|sha256sum -c -
cat > ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.lean <<'NEW_NATIVE_1_LEAN'
import FBFCActualOriginalCoreDefinitionsSelectedDec28
import H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2
import Mathlib.Tactic.Ring
open RectangularH3 RectangularH3.Backwards107
open H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
namespace RectangularH3.Backwards107.YearEnd

/-- Genuine high-deficit FB/FC: the original SmallDeficitCanonical0225
    minimum with the strict upper cap is inactive. Keeping its exact min
    expression explicit allows the old selected native definition to be
    consumed without a full root import. -/
theorem actual_original_finite_top_floor_is_strictly_below_upper_cap
 (a b r:Nat)(ha:25≤a)(hb:a≤b)(hE:3*b<a*b-r):
 r*L a b/(a*b-r)<(a-1)*(b-1)-1:=by
 have h4:4*b≤a*b:=Nat.mul_le_mul_right b (by omega)
 have h1:a*a≤a*b:=Nat.mul_le_mul_left a hb
 have pos:0<a*b-r:=by omega
 have hr:r≤a*b:=by omega
 have hU:(a-1)*(b-1)-1=a*b-a-b:=by
   rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
   omega
 have hpU:0<(a-1)*(b-1)-1:=by rw [hU];omega
 have hL:a*L a b=a*a+a*b-2*a:=by
   unfold L
   rw [Nat.mul_sub,Nat.mul_add,Nat.mul_comm a 2]
 have UL:a*L a b≤3*((a-1)*(b-1)-1):=by
   rw [hL,hU,Nat.mul_sub,Nat.mul_sub]
   omega
 have strict:r*L a b<((a-1)*(b-1)-1)*(a*b-r):=by
   calc
     r*L a b≤(a*b)*L a b:=Nat.mul_le_mul_right (L a b) hr
     _=b*(a*L a b):=by ring
     _≤b*(3*((a-1)*(b-1)-1)):=Nat.mul_le_mul_left b UL
     _=(3*b)*((a-1)*(b-1)-1):=by ring
     _<(a*b-r)*((a-1)*(b-1)-1):=Nat.mul_lt_mul_of_pos_right hE hpU
     _=((a-1)*(b-1)-1)*(a*b-r):=Nat.mul_comm _ _
 exact (Nat.div_lt_iff_lt_mul pos).mpr strict

/-- The actual finite high-rank right endpoint has strict successor
    expected rank; this is not a potential cap plateau. No extra rank
    hypothesis is introduced beyond the genuine original min expression. -/
theorem actual_original_finite_top_min_has_strict_expected_successor
 (a b r c:Nat)(ha:25≤a)(hb:a≤b)(hE:3*b<a*b-r)
 (hc:c=min ((a-1)*(b-1)-1) (r*L a b/(a*b-r))):
 r<expected a b (c+1):=by
 have hfloor:=actual_original_finite_top_floor_is_strictly_below_upper_cap a b r ha hb hE
 have ce:c=r*L a b/(a*b-r):=by rw [hc,min_eq_right hfloor.le]
 have pos:0<a*b-r:=by omega
 have hr:r≤a*b:=by omega
 have next:r*L a b<(c+1)*(a*b-r):=
   (Nat.div_lt_iff_lt_mul pos).mp (by rw [←ce];omega)
 have sum:r+(a*b-r)=a*b:=Nat.add_sub_of_le hr
 have rhs:a*b*c+a*b=r*(c+1)+(a*b-r)*(c+1):=by
   calc
     a*b*c+a*b=a*b*(c+1):=by ring
     _=(r+(a*b-r))*(c+1):=by rw [sum]
     _=r*(c+1)+(a*b-r)*(c+1):=Nat.add_mul _ _ _
 have htop:r*(L a b+c+1)<a*b*c+a*b:=by
   rw [show L a b+c+1=L a b+(c+1) by omega,Nat.mul_add,rhs,Nat.mul_comm (a*b-r) (c+1)]
   omega
 have den:0<L a b+c:=by unfold L;omega
 have h: r<(a*b*c+a*b+(L a b+c))/(L a b+c+1):=
   (original_next_ceil_strictly_larger_iff
      (X:=a*b*c)(Y:=L a b+c)(gain:=a*b)(R:=r) den).mpr htop
 have ee(x:Nat):expected a b x=(a*b*x+(L a b+x)-1)/(L a b+x):=by
   unfold expected L
   rw [show a+b+x-2=a+b-2+x by omega,Nat.ceilDiv_eq_add_pred_div]
 rw [ee (c+1)]
 rw [show L a b+(c+1)=L a b+c+1 by omega,Nat.mul_add,Nat.mul_one]
 rw [show a*b*c+a*b+(L a b+c+1)-1=a*b*c+a*b+(L a b+c) by omega]
 exact h

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_top_floor_is_strictly_below_upper_cap
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_top_min_has_strict_expected_successor
NEW_NATIVE_1_LEAN
printf '%s  %s\n' '951e5a780217744c7870a00c45b996654a0524371689e836c1ef0c42af5d87d4' 'ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.lean <<'NEW_NATIVE_1_AUD'
import ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28
open RectangularH3 RectangularH3.Backwards107
open H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a b r:Nat)(ha:25≤a)(hb:a≤b)(hE:3*b<a*b-r):
 r*L a b/(a*b-r)<(a-1)*(b-1)-1 :=
  @actual_original_finite_top_floor_is_strictly_below_upper_cap a b r ha hb hE

example
 (a b r c:Nat)(ha:25≤a)(hb:a≤b)(hE:3*b<a*b-r)
 (hc:c=min ((a-1)*(b-1)-1) (r*L a b/(a*b-r))):
 r<expected a b (c+1) :=
  @actual_original_finite_top_min_has_strict_expected_successor a b r c ha hb hE hc

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_top_floor_is_strictly_below_upper_cap
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_finite_top_min_has_strict_expected_successor
NEW_NATIVE_1_AUD
printf '%s  %s\n' '5dc658183d16a9cdd6effbd5954ce13742ad5554eae5c1d9de358a922d5bf0a1' 'AuditActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28.lean'|sha256sum -c -
cat > H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.lean <<'NEW_NATIVE_2_LEAN'
import H3OriginalRankTopPhaseAffineNumericWindowDec28R5
import H3ExactIntegerAffineWindowSolverDec28R2
namespace H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28

/-- Exact common numeric envelope of the original finite B and C rank-top
    ports: no W/G/old geometric nonhit is inferred from numerical bounds.
    Use different exact original cap theorems to supply bmin,bmax,rmax;
    in particular external Batch64/Window63 and native caps are distinct. -/
def FiniteNumericPhaseDec28 (a t D u m bmin bmax rmax:Int):Prop:=
 D+1≤m ∧ a≤phaseB D m ∧ bmin≤phaseB D m ∧ phaseB D m≤bmax ∧
 0<phaseR a u m ∧ phaseR a u m≤rmax ∧ phaseB D m<phaseC a t D m ∧
 phaseC a t D m<(a-1)*(phaseB D m-1) ∧ PhaseRankCore a t D u m

def finitePhaseConstraintsDec28 (a t D u bmin bmax rmax:Int):List Constraint:=
 [⟨2,-D,a⟩,⟨2,-D,bmin⟩,⟨-2,D+bmax,0⟩,
  ⟨-a,rmax-u,0⟩,
  ⟨4,denomSlopeOffset a t D,1⟩,
  ⟨slackSlope a t D u,slackOffset a t D u,0⟩,
  ⟨4-slackSlope a t D u,denomSlopeOffset a t D-slackOffset a t D u,1⟩,
  ⟨a-slackSlope a t D u,deficitOffset a D u-slackOffset a t D u,1⟩,
  ⟨a-6,deficitOffset a D u+3*D,1⟩,
  ⟨2*a-4,-(a-1)*(D+1)-a+D+2-t,1⟩]

def exactFinitePhaseWindowDec28 (a t D u bmin bmax rmax:Int):Window:=
 tightenAll ⟨D+1,rmax⟩ (finitePhaseConstraintsDec28 a t D u bmin bmax rmax)

/-- Exact all middle integer points of both currently relevant original finite
    box windows. Width and rank caps are parameters, rather than incorrectly
    replacing existing native Scope with an external smaller bound. -/
theorem exact_original_finite_phase_window_iff_all_numeric_guards
 (a t D u m bmin bmax rmax:Int)(ha:4≤a)(ht:5≤t)(hD:0≤D)(hu:0≤u):
 contains (exactFinitePhaseWindowDec28 a t D u bmin bmax rmax) m ↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax:=by
 unfold exactFinitePhaseWindowDec28
 rw [tighten_all_contains_exactly]
 simp only [contains,finitePhaseConstraintsDec28,List.forall_mem_cons,satisfies,
   Int.neg_mul]
 constructor
 · rintro ⟨⟨mlo,_⟩,ab,blo,bhi,rhi,den,slack,dencap,top,E,strict⟩
   have hm:0<m:=by omega
   have am:0<a*m:=Int.mul_pos (by omega) hm
   have rp:0<phaseR a u m:=by unfold phaseR;omega
   have sr:phaseC a t D m<(a-1)*(phaseB D m-1):=by
     apply Int.lt_of_sub_pos
     rw [phase_original_strict_upper_difference_affine]
     omega
   have rank:PhaseRankCore a t D u m:=by
     unfold PhaseRankCore phaseSlack phaseDenom
     exact ⟨slack,by omega,by omega,by omega,by omega⟩
   unfold FiniteNumericPhaseDec28
   refine ⟨mlo,?_,?_,?_,rp,?_,?_,sr,rank⟩
   · unfold phaseB;omega
   · unfold phaseB;omega
   · unfold phaseB;omega
   · unfold phaseR;omega
   · unfold phaseB phaseC;omega
 · rintro ⟨mlo,ab,blo,bhi,_,rhi,_,sr,rank⟩
   have hm:0≤m:=by omega
   have am:m≤a*m:=by
     have h:=Int.mul_le_mul_of_nonneg_right (by omega:1≤a) hm
     simpa only [Int.one_mul] using h
   have mhi:m≤rmax:=by unfold phaseR at rhi;omega
   change a≤2*m-D at ab
   change bmin≤2*m-D at blo
   change 2*m-D≤bmax at bhi
   change a*m+u≤rmax at rhi
   have s1:1≤(a-1)*(phaseB D m-1)-phaseC a t D m:=by omega
   have sEq:(a-1)*(phaseB D m-1)-phaseC a t D m=
       (2*a-4)*m+(-(a-1)*(D+1)-a+D+2-t):=by
     rw [phase_original_strict_upper_difference_affine,Int.neg_mul]
     omega
   have sp:1≤(2*a-4)*m+(-(a-1)*(D+1)-a+D+2-t):=by
     rw [←sEq]
     exact s1
   unfold PhaseRankCore phaseSlack phaseDenom at rank
   rcases rank with ⟨slack,den,dencap,top,E⟩
   refine ⟨⟨mlo,mhi⟩,by omega,by omega,by omega,by omega,
     by omega,slack,by omega,by omega,by omega,?_⟩
   simpa only [Int.neg_mul] using sp

end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_finite_phase_window_iff_all_numeric_guards
NEW_NATIVE_2_LEAN
printf '%s  %s\n' '508a714cc2eac44a652241fd043c93eff3eb02925057d5eb0a38d213826cb853' 'H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.lean'|sha256sum -c -
cat > AuditH3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.lean <<'NEW_NATIVE_2_AUD'
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28
open H3ExactIntegerAffineWindowSolverDec28
namespace H3OriginalRankTopPhaseAffineNumericWindowDec28
noncomputable section

example
 (a t D u m bmin bmax rmax:Int)(ha:4≤a)(ht:5≤t)(hD:0≤D)(hu:0≤u):
 contains (exactFinitePhaseWindowDec28 a t D u bmin bmax rmax) m ↔
 FiniteNumericPhaseDec28 a t D u m bmin bmax rmax :=
  @exact_original_finite_phase_window_iff_all_numeric_guards a t D u m bmin bmax rmax ha ht hD hu

end
end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_finite_phase_window_iff_all_numeric_guards
NEW_NATIVE_2_AUD
printf '%s  %s\n' '518abb925db8ecf8c486a6a64fd9eb40e48b270b777b0edbf8ab54ac92c2e969' 'AuditH3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.lean'|sha256sum -c -
cat > ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.lean <<'NEW_NATIVE_3_LEAN'
import H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28
import ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5
import H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3
open RectangularH3 RectangularH3.Backwards107
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3CompleteOriginalFlexCycleIntervalDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

def actualPhaseBitDec28 (a u:Nat)(i:Fin a):Nat:=ownerBit a u i.val

def actualPhaseDegreeDec28 (a u D:Nat)(i:Fin a):Nat:=
 D+actualPhaseBitDec28 a u i+actualPhaseBitDec28 a u (finRotate a i)

def actualPhaseReceiptWidthDec28 (a t u D:Nat)(i:Fin a):Nat:=
 a-2+t-actualPhaseDegreeDec28 a u D (finRotate a i)

theorem actual_original_Flex_owner_is_the_fixed_native_floor_word_phase
 (a b t m u:Nat)(ha:0<a)(hr:expected a b (L a b+t)=a*m+u)(i:Fin a):
 RectangularH3.EarlyTransport46.balancedOwner100 a (expected a b (L a b+t)) i=
 m+actualPhaseBitDec28 a u i:=by
 rw [hr]
 change (i.val+1)*(a*m+u)/a-i.val*(a*m+u)/a=m+ownerBit a u i.val
 exact exact_owner_floor_word_is_fixed_remainder_phase a m u i.val ha

theorem actual_original_Flex_degree_is_fixed_in_phase
 (a t m u D:Nat)(ha:0<a)(hm:D≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)(i:Fin a):
 RectangularH3.EarlyTransport46.thirdDegree100 a (2*m-D) (expected a (2*m-D) (L a (2*m-D)+t)) i=
 actualPhaseDegreeDec28 a u D i:=by
 change RectangularH3.EarlyTransport46.balancedOwner100 a (expected a (2*m-D) (L a (2*m-D)+t)) i+
   RectangularH3.EarlyTransport46.balancedOwner100 a (expected a (2*m-D) (L a (2*m-D)+t)) (finRotate a i)-
   (2*m-D)=_
 rw [actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a (2*m-D) t m u ha hr i,
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a (2*m-D) t m u ha hr (finRotate a i)]
 exact original_degree_fixed_phase m D (actualPhaseBitDec28 a u i)
   (actualPhaseBitDec28 a u (finRotate a i)) hm

/-- These four coefficient pairs belong to the actual original owner label.
    No new row or receiver is chosen when m changes. -/
def actualPhaseSupplySlopeDec28 (a u D:Nat)(i:Fin a):Int:=actualPhaseDegreeDec28 a u D i
def actualPhaseSupplyConstDec28 (a u D:Nat)(i:Fin a):Int:=
 (actualPhaseBitDec28 a u i:Int)*actualPhaseDegreeDec28 a u D i
def actualPhaseWeightSlopeDec28 (a t u D:Nat)(i:Fin a):Int:=actualPhaseReceiptWidthDec28 a t u D i
def actualPhaseWeightConstDec28 (a t u D:Nat)(i:Fin a):Int:=
 -(((D:Int)+actualPhaseBitDec28 a u (finRotate a (finRotate a i)))*actualPhaseReceiptWidthDec28 a t u D i)
def actualPhaseCellSlopeDec28 (a:Nat):Int:=(a:Int)-2
def actualPhaseCellConstDec28 (a u:Nat)(i:Fin a):Int:=
 (u:Int)-actualPhaseBitDec28 a u (finRotate a i)-actualPhaseBitDec28 a u (finRotate a (finRotate a i))
def actualPhaseCostConstDec28 (a t u D:Nat)(i:Fin a):Int:=
 (actualPhaseBitDec28 a u i:Int)+actualPhaseBitDec28 a u ((finRotate a).symm i)+
 ((actualPhaseReceiptWidthDec28 a t u D i-1:Nat):Int)*
 (max (actualPhaseDegreeDec28 a u D i) (actualPhaseDegreeDec28 a u D ((finRotate a).symm i)):Int)

/-- Every single scalar array used by the already K-checked original Flex40
    complete circulation is literally affine on this exact fixed remainder
    phase. The expected-rank identity is an explicit separate arithmetic
    obligation; no rank value is weakened or guessed here. -/
theorem all_four_actual_original_Flex_arrays_affine_on_true_phase
 (a t m u D:Nat)(ha:4≤a)(hu:u<a)(hm:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)(i:Fin a):
 (actualFlexSupplyDec28 a (2*m-D) t i:Int)=
    actualPhaseSupplySlopeDec28 a u D i*m+actualPhaseSupplyConstDec28 a u D i ∧
 (actualFlexReceiverWeightDec28 a (2*m-D) t i:Int)=
    actualPhaseWeightSlopeDec28 a t u D i*m+actualPhaseWeightConstDec28 a t u D i ∧
 (actualFlexReceiverCellDec28 a (2*m-D) t i:Int)=
    actualPhaseCellSlopeDec28 a*m+actualPhaseCellConstDec28 a u i ∧
 (actualFlexReceiverCostDec28 a (2*m-D) t i:Int)=
    2*(m:Int)+actualPhaseCostConstDec28 a t u D i:=by
 let b:=2*m-D
 let r:=expected a b (L a b+t)
 let c:=L a b+t
 let N:=finRotate a
 let P:=N.symm
 let δ:=actualPhaseBitDec28 a u
 let d:=actualPhaseDegreeDec28 a u D
 let e:=actualPhaseReceiptWidthDec28 a t u D
 have ap:0<a:=by omega
 have own(g:Fin a):RectangularH3.EarlyTransport46.balancedOwner100 a r g=m+δ g:=
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b t m u ap hr g
 have deg(g:Fin a):RectangularH3.EarlyTransport46.thirdDegree100 a b r g=d g:=
   actual_original_Flex_degree_is_fixed_in_phase a t m u D ap (by omega) hr g
 have bit(g:Fin a):δ g≤1:=ownerBit_at_most_one a u g.val ap hu
 have ew(g:Fin a):c-b-d (N g)=e g:=by
   change a+b-2+t-b-d (N g)=a-2+t-d (N g)
   exact original_receiving_width_fixed_phase a b t (d (N g)) ha
 refine ⟨?_,?_,?_,?_⟩
 · change ((RectangularH3.EarlyTransport46.balancedOwner100 a r i*
       RectangularH3.EarlyTransport46.thirdDegree100 a b r i:Nat):Int)=
     (d i:Int)*m+(δ i:Int)*d i
   rw [own i,deg i]
   exact original_owner_supply_affine m (δ i) (d i)
 · change (((b-RectangularH3.EarlyTransport46.balancedOwner100 a r (N (N i)))*
      (c-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i)):Nat):Int)=
      (e i:Int)*m+(-(((D:Int)+δ (N (N i)))*e i))
   rw [own (N (N i)),deg (N i),ew i]
   rw [←Int.sub_eq_add_neg]
   exact original_receiver_weight_affine m D (δ (N (N i))) (e i) (by have h:=bit (N (N i));omega)
 · change (((r-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i)):Nat):Int)=
      ((a:Int)-2)*m+((u:Int)-δ (N i)-δ (N (N i)))
   rw [deg (N i),show r=a*m+u from hr]
   change (((a*m+u)-(2*m-D)-(D+δ (N i)+δ (N (N i))):Nat):Int)=_
   -- Use the exact expected rank identity before casting any subtraction.
   -- The preceding r is definitional r; rw must retain the physical rank.
   have h0:=original_receiver_cells_affine a m u D (δ (N i)) (δ (N (N i)))
       ha (by omega) (by omega) (bit (N i)) (bit (N (N i)))
   omega
 · change (((RectangularH3.EarlyTransport46.balancedOwner100 a r i+
      RectangularH3.EarlyTransport46.balancedOwner100 a r (P i)+
      (c-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i)-1)*
        max (RectangularH3.EarlyTransport46.thirdDegree100 a b r i)
          (RectangularH3.EarlyTransport46.thirdDegree100 a b r (P i))):Nat):Int)=_
   rw [own i,own (P i),deg (N i),deg i,deg (P i),ew i]
   change _=2*(m:Int)+((δ i:Int)+δ (P i)+((e i-1:Nat):Int)*(max (d i) (d (P i)):Int))
   have q:=original_receiver_cost_affine m (δ i) (δ (P i)) (e i) (max (d i) (d (P i)))
   omega

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_owner_is_the_fixed_native_floor_word_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_degree_is_fixed_in_phase
#print axioms RectangularH3.Backwards107.YearEnd.all_four_actual_original_Flex_arrays_affine_on_true_phase
NEW_NATIVE_3_LEAN
printf '%s  %s\n' '73324beccf229729a2d9117b9586231e11766d947504fae1f94e793fa18b2b0f' 'ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.lean <<'NEW_NATIVE_3_AUD'
import ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28
open RectangularH3 RectangularH3.Backwards107
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3CompleteOriginalFlexCycleIntervalDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a b t m u:Nat)(ha:0<a)(hr:expected a b (L a b+t)=a*m+u)(i:Fin a):
 RectangularH3.EarlyTransport46.balancedOwner100 a (expected a b (L a b+t)) i=
 m+actualPhaseBitDec28 a u i :=
  @actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b t m u ha hr i

example
 (a t m u D:Nat)(ha:0<a)(hm:D≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)(i:Fin a):
 RectangularH3.EarlyTransport46.thirdDegree100 a (2*m-D) (expected a (2*m-D) (L a (2*m-D)+t)) i=
 actualPhaseDegreeDec28 a u D i :=
  @actual_original_Flex_degree_is_fixed_in_phase a t m u D ha hm hr i

example
 (a t m u D:Nat)(ha:4≤a)(hu:u<a)(hm:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)(i:Fin a):
 (actualFlexSupplyDec28 a (2*m-D) t i:Int)=
    actualPhaseSupplySlopeDec28 a u D i*m+actualPhaseSupplyConstDec28 a u D i ∧
 (actualFlexReceiverWeightDec28 a (2*m-D) t i:Int)=
    actualPhaseWeightSlopeDec28 a t u D i*m+actualPhaseWeightConstDec28 a t u D i ∧
 (actualFlexReceiverCellDec28 a (2*m-D) t i:Int)=
    actualPhaseCellSlopeDec28 a*m+actualPhaseCellConstDec28 a u i ∧
 (actualFlexReceiverCostDec28 a (2*m-D) t i:Int)=
    2*(m:Int)+actualPhaseCostConstDec28 a t u D i :=
  @all_four_actual_original_Flex_arrays_affine_on_true_phase a t m u D ha hu hm hr i

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_owner_is_the_fixed_native_floor_word_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_degree_is_fixed_in_phase
#print axioms RectangularH3.Backwards107.YearEnd.all_four_actual_original_Flex_arrays_affine_on_true_phase
NEW_NATIVE_3_AUD
printf '%s  %s\n' 'a6fc92e6b045a49df6230726f3331a280761ad8f4e45c9b770a0598c61e0d25d' 'AuditActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.lean'|sha256sum -c -
cat > PureOriginalFlexFinitePhaseEndpointCheckerDec28.lean <<'NEW_NATIVE_4_LEAN'
import FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2
import H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3CompleteOriginalFlexCycleIntervalDec28
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28

namespace H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
/-- Computable original owner labels, fixed phase d, and four exact physical
    arrays. No old raw definition is invoked by the numerical checker. -/
def owner (a u m:Nat)(i:Fin a):Nat:=m+ownerBit a u i.val

def degree (a u D:Nat)(i:Fin a):Nat:=
 D+ownerBit a u i.val+ownerBit a u (finRotate a i).val

def supply (a u D m:Nat)(i:Fin a):Nat:=owner a u m i*degree a u D i

def weight (a t u D m:Nat)(i:Fin a):Nat:=
 let b:=2*m-D
 let c:=a+b-2+t
 let N:=finRotate a
 (b-owner a u m (N (N i)))*(c-b-degree a u D (N i))

def cell (a u D m:Nat)(i:Fin a):Nat:=
 (a*m+u)-(2*m-D)-degree a u D (finRotate a i)

def cost (a t u D m:Nat)(i:Fin a):Nat:=
 let b:=2*m-D
 let c:=a+b-2+t
 let N:=finRotate a
 let P:=N.symm
 owner a u m i+owner a u m (P i)+(c-b-degree a u D (N i)-1)*
 max (degree a u D i) (degree a u D (P i))

/-- Complete finite numeric certificate on one actual phase endpoint;
    exactly the mask/seat/pay/linear interval scan of the physical Flex40
    candidate. No independent circulation or rounding for another owner. -/
def Ready (a t D u m:Nat):Prop:=
 let b:=2*m-D
 let c:=a+b-2+t
 let N:=finRotate a
 let P:=N.symm
 let M:=owner a u m
 let d:=degree a u D
 4≤a∧1≤b∧
 (∀i,2*d i+1≤c-b-d (P (N (N i))) ∧ 2*d i+1≤c-b-d (P (N (N (N i)))))∧
 b≤2*m∧m+1≤b∧
 checkCycle (extend (supply a u D m))
   (diffLo (supply a u D m) (weight a t u D m) (cost a t u D m))
   (diffHi (supply a u D m) (weight a t u D m) (cell a u D m)) a=true∧
 ∀g,(0<d g∧3*d g+2≤M g)∧1≤c-b-d (P g)

instance (a t D u m:Nat) : Decidable (Ready a t D u m):=by
 unfold Ready
 dsimp only
 infer_instance

def check (a t D u m:Nat):Bool:=decide (Ready a t D u m)

theorem check_true_iff_exact_numeric_endpoint (a t D u m:Nat):
 check a t D u m=true↔Ready a t D u m:=decide_eq_true_iff

end H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
#print axioms H3PureOriginalFlexFinitePhaseEndpointCheckerDec28.check_true_iff_exact_numeric_endpoint
NEW_NATIVE_4_LEAN
printf '%s  %s\n' '5604f50af7a60e66035d95272089e71161b6df841acabbe1dbc1e2bd4ff1b06d' 'PureOriginalFlexFinitePhaseEndpointCheckerDec28.lean'|sha256sum -c -
cat > AuditPureOriginalFlexFinitePhaseEndpointCheckerDec28.lean <<'NEW_NATIVE_4_AUD'
import PureOriginalFlexFinitePhaseEndpointCheckerDec28
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3CompleteOriginalFlexCycleIntervalDec28
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
namespace H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
noncomputable section

example (a t D u m:Nat):
 check a t D u m=true↔Ready a t D u m :=
  @check_true_iff_exact_numeric_endpoint a t D u m

end
end H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
#print axioms H3PureOriginalFlexFinitePhaseEndpointCheckerDec28.check_true_iff_exact_numeric_endpoint
NEW_NATIVE_4_AUD
printf '%s  %s\n' '999a5c1bb1927539cfb1b2fe57a0de7c49f347cbfbedf7398fefa9ad1065c5d9' 'AuditPureOriginalFlexFinitePhaseEndpointCheckerDec28.lean'|sha256sum -c -
cat > ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.lean <<'NEW_NATIVE_5_LEAN'
import PureOriginalFlexFinitePhaseEndpointCheckerDec28
import ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28
open RectangularH3 RectangularH3.Backwards107
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- Exact original finite-owner arrays equal the pure executable same-label
    phase arrays. This public bridge shares physical identities with the
    original FreeFrame/other finite providers; the rank/owner hypotheses are
    unchanged. -/
theorem actual_original_Flex_four_same_owner_arrays_equal_pure_phase
 (a t D u m:Nat)(ha:4≤a)(hD:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u):
 actualFlexSupplyDec28 a (2*m-D) t=supply a u D m∧
 actualFlexReceiverWeightDec28 a (2*m-D) t=weight a t u D m∧
 actualFlexReceiverCellDec28 a (2*m-D) t=cell a u D m∧
 actualFlexReceiverCostDec28 a (2*m-D) t=cost a t u D m:=by
 let b:=2*m-D
 let c:=L a b+t
 let r:=expected a b c
 let N:=finRotate a
 let P:=N.symm
 have ap:0<a:=by omega
 have M(i:Fin a):RectangularH3.EarlyTransport46.balancedOwner100 a r i=owner a u m i:=
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b t m u ap hr i
 have d(i:Fin a):RectangularH3.EarlyTransport46.thirdDegree100 a b r i=degree a u D i:=
   actual_original_Flex_degree_is_fixed_in_phase a t m u D ap (by omega) hr i
 have U:actualFlexSupplyDec28 a b t=supply a u D m:=by
   funext i
   change RectangularH3.EarlyTransport46.balancedOwner100 a r i*
      RectangularH3.EarlyTransport46.thirdDegree100 a b r i=owner a u m i*degree a u D i
   rw [M i,d i]
 have W:actualFlexReceiverWeightDec28 a b t=weight a t u D m:=by
   funext i
   change (b-RectangularH3.EarlyTransport46.balancedOwner100 a r (N (N i)))*
     (c-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i))=
     (b-owner a u m (N (N i)))*(c-b-degree a u D (N i))
   rw [M (N (N i)),d (N i)]
 have C:actualFlexReceiverCellDec28 a b t=cell a u D m:=by
   funext i
   change r-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i)=
     (a*m+u)-b-degree a u D (N i)
   rw [d (N i),show r=a*m+u from hr]
 have K:actualFlexReceiverCostDec28 a b t=cost a t u D m:=by
   funext i
   change RectangularH3.EarlyTransport46.balancedOwner100 a r i+
      RectangularH3.EarlyTransport46.balancedOwner100 a r (P i)+
       (c-b-RectangularH3.EarlyTransport46.thirdDegree100 a b r (N i)-1)*
         max (RectangularH3.EarlyTransport46.thirdDegree100 a b r i)
           (RectangularH3.EarlyTransport46.thirdDegree100 a b r (P i))=
       owner a u m i+owner a u m (P i)+(c-b-degree a u D (N i)-1)*max (degree a u D i) (degree a u D (P i))
   rw [M i,M (P i),d (N i),d i,d (P i)]
 exact ⟨U,W,C,K⟩

/-- Exact native Flex readiness is equivalent to a fully executable pure
    integer endpoint certificate in the actual rank phase. Each of the
    four same-owner numerical arrays is definitionally the original physical
    one after the proven original owner/degree and expected-rank identities. -/
theorem actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint
 (a t D u m:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t ↔ Ready a t D u m:=by
 let b:=2*m-D
 let c:=L a b+t
 let r:=expected a b c
 let N:=finRotate a
 let P:=N.symm
 have ap:0<a:=by omega
 have M(i:Fin a):RectangularH3.EarlyTransport46.balancedOwner100 a r i=owner a u m i:=
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b t m u ap hr i
 have d(i:Fin a):RectangularH3.EarlyTransport46.thirdDegree100 a b r i=degree a u D i:=
   actual_original_Flex_degree_is_fixed_in_phase a t m u D ap (by omega) hr i
 have mf:r/a=m:=by
   calc
     r/a=(a*m+u)/a:=congrArg (fun q:Nat=>q/a) hr
     _=m+u/a:=Nat.mul_add_div ap m u
     _=m:=by rw [Nat.div_eq_of_lt hu,Nat.add_zero]
 obtain ⟨U,W,C,K⟩:=actual_original_Flex_four_same_owner_arrays_equal_pure_phase a t D u m ha hD hr
 change ActualFlex40CompleteIntervalReadyDec28 a b t↔_
 unfold ActualFlex40CompleteIntervalReadyDec28 Ready u5OriginalRealTwoPacketSeatsDec26
 dsimp only
 rw [U,W,C,K,mf]
 simp only [M,d]

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_four_same_owner_arrays_equal_pure_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint
NEW_NATIVE_5_LEAN
printf '%s  %s\n' 'ae8c4cf34928dbc553359cb9afea61329cdf435b1a92e2dd6330f9debab61e02' 'ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.lean <<'NEW_NATIVE_5_AUD'
import ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28
open RectangularH3 RectangularH3.Backwards107
open H3FlexExactFixedRemainderDegreePhaseDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example (a t D u m:Nat)(ha:4≤a)(hD:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u):
 actualFlexSupplyDec28 a (2*m-D) t=supply a u D m∧
 actualFlexReceiverWeightDec28 a (2*m-D) t=weight a t u D m∧
 actualFlexReceiverCellDec28 a (2*m-D) t=cell a u D m∧
 actualFlexReceiverCostDec28 a (2*m-D) t=cost a t u D m :=
 @actual_original_Flex_four_same_owner_arrays_equal_pure_phase a t D u m ha hD hr

example
 (a t D u m:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t ↔ Ready a t D u m :=
  @actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint a t D u m ha hu hD hr

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex_four_same_owner_arrays_equal_pure_phase
#print axioms RectangularH3.Backwards107.YearEnd.actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint
NEW_NATIVE_5_AUD
printf '%s  %s\n' 'f9cf65009c49d9551faf5934119e089536da3f87b0badc1bdb56a30a8ed88afd' 'AuditActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.lean'|sha256sum -c -
cat > ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.lean <<'NEW_NATIVE_6_LEAN'
import ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28
import ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28
open RectangularH3 RectangularH3.Backwards107
open H3CompleteOriginalFlexCycleIntervalDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- The original Flex seats and all physical pay bounds survive the same
    fixed remainder phase. The actual expected rank is required at both
    widths; the original Nat subtractions and actual owner permutation stay. -/
theorem actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready
 (a t D u m0 m:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m0)(hle:m0≤m)
 (hr0:expected a (2*m0-D) (L a (2*m0-D)+t)=a*m0+u)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a (2*m0-D) t):
 ActualFlex40ExactNonflowGuardsDec28 a (2*m-D) t:=by
 let b0:=2*m0-D
 let b:=2*m-D
 let r0:=expected a b0 (L a b0+t)
 let r:=expected a b (L a b+t)
 let d:=actualPhaseDegreeDec28 a u D
 let δ:=actualPhaseBitDec28 a u
 have ap:0<a:=by omega
 have dg0(i:Fin a):RectangularH3.EarlyTransport46.thirdDegree100 a b0 r0 i=d i:=
   actual_original_Flex_degree_is_fixed_in_phase a t m0 u D ap (by omega) hr0 i
 have dg(i:Fin a):RectangularH3.EarlyTransport46.thirdDegree100 a b r i=d i:=
   actual_original_Flex_degree_is_fixed_in_phase a t m u D ap (by omega) hr i
 have own0(i:Fin a):RectangularH3.EarlyTransport46.balancedOwner100 a r0 i=m0+δ i:=
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b0 t m0 u ap hr0 i
 have own(i:Fin a):RectangularH3.EarlyTransport46.balancedOwner100 a r i=m+δ i:=
   actual_original_Flex_owner_is_the_fixed_native_floor_word_phase a b t m u ap hr i
 have ce0:L a b0+t-b0=a-2+t:=by change a+b0-2+t-b0=a-2+t;omega
 have ce:L a b+t-b=a-2+t:=by change a+b-2+t-b=a-2+t;omega
 have mf:r/a=m:=by
   calc
     r/a=(a*m+u)/a:=congrArg (fun q:Nat=>q/a) hr
     _=m+u/a:=Nat.mul_add_div ap m u
     _=m:=by rw [Nat.div_eq_of_lt hu,Nat.add_zero]
 unfold ActualFlex40CompleteIntervalReadyDec28 at h0
 dsimp only at h0
 obtain ⟨_,_,seat0,_,_,_,pay0⟩:=h0
 have seats:u5OriginalRealTwoPacketSeatsDec26 a b t:=by
   unfold u5OriginalRealTwoPacketSeatsDec26 at seat0 ⊢
   dsimp only at seat0 ⊢
   intro i
   have h:=seat0 i
   simp only [dg0,ce0] at h
   simp only [dg,ce]
   exact h
 unfold ActualFlex40ExactNonflowGuardsDec28
 dsimp only
 refine ⟨ha,?_,seats,?_,?_,?_⟩
 · change 1≤b
   have hb: D+1≤m:=by omega
   dsimp [b]
   omega
 · change b≤2*(r/a)
   rw [mf]
   dsimp [b]
   omega
 · change r/a+1≤b
   rw [mf]
   dsimp [b]
   omega
 · intro g
   have h:=pay0 g
   simp only [dg0,own0,ce0] at h
   simp only [dg,own,ce]
   omega

/-- Actual, same native Flex40 readiness for every integral middle m with
    the genuine expected-rank formula. Only the two original ready endpoints
    need circulation witnesses. The nonflow conditions are proved from the
    lower endpoint rather than inserted as extra geometric supply. -/
theorem actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m0)
 (hle0:m0≤m)(hle1:m≤m1)(hlt:m0<m1)
 (hr0:expected a (2*m0-D) (L a (2*m0-D)+t)=a*m0+u)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)
 (hr1:expected a (2*m1-D) (L a (2*m1-D)+t)=a*m1+u)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a (2*m0-D) t)
 (h1:ActualFlex40CompleteIntervalReadyDec28 a (2*m1-D) t):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t:=by
 let w0: Int:=(m1:Int)-m
 let w1: Int:=(m:Int)-m0
 have w0n:0≤w0:=by dsimp [w0];omega
 have w1n:0≤w1:=by dsimp [w1];omega
 have wsum:w0+w1=(m1:Int)-m0:=by dsimp [w0,w1];omega
 have wp:0<w0+w1:=by rw [wsum];omega
 have midGuards:=actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready a t D u m0 m ha hu hD hle0 hr0 hr h0
 have eq0(i:Fin a):=all_four_actual_original_Flex_arrays_affine_on_true_phase a t m0 u D ha hu hD hr0 i
 have eqm(i:Fin a):=all_four_actual_original_Flex_arrays_affine_on_true_phase a t m u D ha hu (by omega) hr i
 have eq1(i:Fin a):=all_four_actual_original_Flex_arrays_affine_on_true_phase a t m1 u D ha hu (by omega) hr1 i
 have id(s k:Int):
    (s*(m:Int)+k)*(w0+w1)=w0*(s*(m0:Int)+k)+w1*(s*(m1:Int)+k):=by
   rw [wsum]
   exact affine_integer_common_denominator_identity s k (m0:Int) (m:Int) (m1:Int)
 apply actual_Flex40_ready_from_two_actual_affine_endpoint_flows a
   (2*m0-D) (2*m-D) (2*m1-D) t w0 w1 w0n w1n wp _ _ _ _ midGuards h0 h1
 · intro i
   rw [(eqm i).1,(eq0 i).1,(eq1 i).1]
   exact id _ _
 · intro i
   rw [(eqm i).2.1,(eq0 i).2.1,(eq1 i).2.1]
   exact id _ _
 · intro i
   rw [(eqm i).2.2.1,(eq0 i).2.2.1,(eq1 i).2.2.1]
   exact id _ _
 · intro i
   rw [(eqm i).2.2.2,(eq0 i).2.2.2,(eq1 i).2.2.2]
   exact id _ _

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase
NEW_NATIVE_6_LEAN
printf '%s  %s\n' 'da6282faa758d46c1350af1debd47be2a4e92b11b8af45f018d1d6913e032f3a' 'ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.lean <<'NEW_NATIVE_6_AUD'
import ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28
open RectangularH3 RectangularH3.Backwards107
open H3CompleteOriginalFlexCycleIntervalDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m0 m:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m0)(hle:m0≤m)
 (hr0:expected a (2*m0-D) (L a (2*m0-D)+t)=a*m0+u)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a (2*m0-D) t):
 ActualFlex40ExactNonflowGuardsDec28 a (2*m-D) t :=
  @actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready a t D u m0 m ha hu hD hle hr0 hr h0

example
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(hD:D+1≤m0)
 (hle0:m0≤m)(hle1:m≤m1)(hlt:m0<m1)
 (hr0:expected a (2*m0-D) (L a (2*m0-D)+t)=a*m0+u)
 (hr:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u)
 (hr1:expected a (2*m1-D) (L a (2*m1-D)+t)=a*m1+u)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a (2*m0-D) t)
 (h1:ActualFlex40CompleteIntervalReadyDec28 a (2*m1-D) t):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t :=
  @actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase a t D u m0 m m1 ha hu hD hle0 hle1 hlt hr0 hr hr1 h0 h1

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase
NEW_NATIVE_6_AUD
printf '%s  %s\n' '762e0bb4564a2403f6c56d996cd7e76513ffb6d57271bda55786983b8630233c' 'AuditActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.lean'|sha256sum -c -
cat > ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.lean <<'NEW_NATIVE_7_LEAN'
import ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2
import ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28
import ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- The exact native original Flex Bool is paid at all actual integral rank-top
    phases in a certified affine interval. Works for B and C, including D=0
    where the actual adjacent d_i is positive and both physical endpoint
    witnesses exist. No new physical geometry or extra supplier assumption. -/
theorem actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(d0:D+1≤m0)
 (lo:m0≤m)(hi:m≤m1)
 (core0:PhaseRankCore a t D u m0)(core1:PhaseRankCore a t D u m1)
 (p0:check a t D u m0=true)(p1:check a t D u m1=true):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t:=by
 have corem:=true_phase_rank_core_between_endpoints (a:=a) (t:=t) (D:=D) (u:=u) (m0:=m0) (m:=m) (m1:=m1) (by omega) (by omega) core0 core1
 have dm:D+1≤m:=by omega
 have d1:D+1≤m1:=by omega
 have r0:expected a (2*m0-D) (L a (2*m0-D)+t)=a*m0+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m0 ha d0 core0).1
 have rm:expected a (2*m-D) (L a (2*m-D)+t)=a*m+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m ha dm corem).1
 have r1:expected a (2*m1-D) (L a (2*m1-D)+t)=a*m1+u:=
   (actual_original_expected_ranktop_large_deficit_from_affine_phase a t D u m1 ha d1 core1).1
 have ready0:ActualFlex40CompleteIntervalReadyDec28 a (2*m0-D) t:=
   (actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint a t D u m0 ha hu d0 r0).mpr
     ((check_true_iff_exact_numeric_endpoint a t D u m0).mp p0)
 have ready1:ActualFlex40CompleteIntervalReadyDec28 a (2*m1-D) t:=
   (actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint a t D u m1 ha hu d1 r1).mpr
     ((check_true_iff_exact_numeric_endpoint a t D u m1).mp p1)
 by_cases h:m0=m1
 · have h':m=m0:=by omega
   rw [h']
   exact ready0
 · exact actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase
      a t D u m0 m m1 ha hu d0 lo hi (by omega) r0 rm r1 ready0 ready1

theorem actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(d0:D+1≤m0)
 (lo:m0≤m)(hi:m≤m1)
 (core0:PhaseRankCore a t D u m0)(core1:PhaseRankCore a t D u m1)
 (p0:check a t D u m0=true)(p1:check a t D u m1=true):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true:=by
 change decide (ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t)=true
 exact decide_eq_true (actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints
   a t D u m0 m m1 ha hu d0 lo hi core0 core1 p0 p1)

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints
NEW_NATIVE_7_LEAN
printf '%s  %s\n' '89bc857dcd7841abff30585edf446ebc1145454044c4c072a083f38693256bce' 'ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.lean <<'NEW_NATIVE_7_AUD'
import ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(d0:D+1≤m0)
 (lo:m0≤m)(hi:m≤m1)
 (core0:PhaseRankCore a t D u m0)(core1:PhaseRankCore a t D u m1)
 (p0:check a t D u m0=true)(p1:check a t D u m1=true):
 ActualFlex40CompleteIntervalReadyDec28 a (2*m-D) t :=
  @actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints a t D u m0 m m1 ha hu d0 lo hi core0 core1 p0 p1

example
 (a t D u m0 m m1:Nat)(ha:4≤a)(hu:u<a)(d0:D+1≤m0)
 (lo:m0≤m)(hi:m≤m1)
 (core0:PhaseRankCore a t D u m0)(core1:PhaseRankCore a t D u m1)
 (p0:check a t D u m0=true)(p1:check a t D u m1=true):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true :=
  @actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints a t D u m0 m m1 ha hu d0 lo hi core0 core1 p0 p1

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints
NEW_NATIVE_7_AUD
printf '%s  %s\n' '1c09266e8a988ea2ee86184a359110dd857de0363c226cfd4c7d529872823eba' 'AuditActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.lean'|sha256sum -c -
cat > ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.lean <<'NEW_NATIVE_8_LEAN'
import ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28
import H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
namespace RectangularH3.Backwards107.YearEnd
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28

/-- Exactly two physical checker calls for one complete whole rank-top phase.
    If window empty the result is vacuously true. The exact cap parameters
    allow actual native/external FB and FC separately, never replacing scope
    by mere numeric cap. -/
def actualFinitePaidFlexPhaseWindowDec28 (a t D u bmin bmax rmax:Nat):Bool:=
 let q:=exactFinitePhaseWindowDec28 a t D u bmin bmax rmax
 if q.lo≤q.hi then check a t D u q.lo.toNat && check a t D u q.hi.toNat
 else true

theorem actual_finite_paid_phase_window_supplies_original_physical_ready_for_every_numeric_point
 (a t D u m bmin bmax rmax:Nat)(ha:4≤a)(ht:5≤t)(hu:u<a)
 (scope:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax)
 (paid:actualFinitePaidFlexPhaseWindowDec28 a t D u bmin bmax rmax=true):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true:=by
 let q:=exactFinitePhaseWindowDec28 (a:Int) t D u bmin bmax rmax
 have ap:(4:Int)≤a:=by omega
 have tp:(5:Int)≤t:=by omega
 have d0:(0:Int)≤D:=by omega
 have u0:(0:Int)≤u:=by omega
 have exactMem(z:Int):contains q z↔FiniteNumericPhaseDec28 a t D u z bmin bmax rmax:=
   exact_original_finite_phase_window_iff_all_numeric_guards a t D u z bmin bmax rmax ap tp d0 u0
 have mem:contains q m:=(exactMem m).mpr scope
 have wnd:q.lo≤q.hi:=Int.le_trans mem.1 mem.2
 have hlo:FiniteNumericPhaseDec28 a t D u q.lo bmin bmax rmax:=(exactMem q.lo).mp ⟨Int.le_refl _,wnd⟩
 have hhi:FiniteNumericPhaseDec28 a t D u q.hi bmin bmax rmax:=(exactMem q.hi).mp ⟨wnd,Int.le_refl _⟩
 have loNonneg:0≤q.lo:=by have h:=hlo.1;omega
 have hiNonneg:0≤q.hi:=by omega
 let m0:=q.lo.toNat
 let m1:=q.hi.toNat
 have cast0:(m0:Int)=q.lo:=Int.toNat_of_nonneg loNonneg
 have cast1:(m1:Int)=q.hi:=Int.toNat_of_nonneg hiNonneg
 have mlo:m0≤m:=by have h:=mem.1;omega
 have mhi:m≤m1:=by have h:=mem.2;omega
 have n0:FiniteNumericPhaseDec28 a t D u m0 bmin bmax rmax:=by rw [cast0];exact hlo
 have n1:FiniteNumericPhaseDec28 a t D u m1 bmin bmax rmax:=by rw [cast1];exact hhi
 have dlow:D+1≤m0:=by have h:=n0.1;omega
 have endpoints:check a t D u m0=true∧check a t D u m1=true:=by
   change (if q.lo≤q.hi then check a t D u m0 && check a t D u m1 else true)=true at paid
   rw [if_pos wnd,Bool.and_eq_true] at paid
   exact paid
 have co0:PhaseRankCore a t D u m0:=n0.2.2.2.2.2.2.2.2
 have co1:PhaseRankCore a t D u m1:=n1.2.2.2.2.2.2.2.2
 exact actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints
   a t D u m0 m m1 ha hu dlow mlo mhi co0 co1 endpoints.1 endpoints.2

end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_finite_paid_phase_window_supplies_original_physical_ready_for_every_numeric_point
NEW_NATIVE_8_LEAN
printf '%s  %s\n' '13071a3355bee344bb17ecd33829f5ec8fa0a2db4811e00fb1a59b3f9fea7856' 'ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.lean <<'NEW_NATIVE_8_AUD'
import ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28
open RectangularH3 RectangularH3.Backwards107
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
open H3PureOriginalFlexFinitePhaseEndpointCheckerDec28
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example
 (a t D u m bmin bmax rmax:Nat)(ha:4≤a)(ht:5≤t)(hu:u<a)
 (scope:FiniteNumericPhaseDec28 a t D u m bmin bmax rmax)
 (paid:actualFinitePaidFlexPhaseWindowDec28 a t D u bmin bmax rmax=true):
 actualFlex40CompleteIntervalBoolDec28 a (2*m-D) t=true :=
  @actual_finite_paid_phase_window_supplies_original_physical_ready_for_every_numeric_point a t D u m bmin bmax rmax ha ht hu scope paid

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_finite_paid_phase_window_supplies_original_physical_ready_for_every_numeric_point
NEW_NATIVE_8_AUD
printf '%s  %s\n' 'b1e788ca8d9246035e345d7be3c13587d5ad93b567272560590957c5497fbc70' 'AuditActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28.lean'|sha256sum -c -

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
run_stage ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_iff_affine_phase RectangularH3.Backwards107.YearEnd.actual_original_expected_ranktop_large_deficit_from_affine_phase RectangularH3.Backwards107.YearEnd.actual_original_true_ranktop_has_exact_Euclidean_owner_phase || true
run_stage ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFiniteRankTopMinUpperHasStrictExpectedSuccessorDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_finite_top_floor_is_strictly_below_upper_cap RectangularH3.Backwards107.YearEnd.actual_original_finite_top_min_has_strict_expected_successor || true
run_stage H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28 H3-FBFC-Native-Phase-Actual-Ready-H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28-Strict-Type-Independent-K-Dec28.tar.xz H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_original_finite_phase_window_iff_all_numeric_guards || true
run_stage ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_Flex_owner_is_the_fixed_native_floor_word_phase RectangularH3.Backwards107.YearEnd.actual_original_Flex_degree_is_fixed_in_phase RectangularH3.Backwards107.YearEnd.all_four_actual_original_Flex_arrays_affine_on_true_phase || true
run_stage PureOriginalFlexFinitePhaseEndpointCheckerDec28 H3-FBFC-Native-Phase-Actual-Ready-PureOriginalFlexFinitePhaseEndpointCheckerDec28-Strict-Type-Independent-K-Dec28.tar.xz H3PureOriginalFlexFinitePhaseEndpointCheckerDec28.check_true_iff_exact_numeric_endpoint || true
if test -f PureOriginalFlexFinitePhaseEndpointCheckerDec28.actual-K-accepted && test -f ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.actual-K-accepted;then run_stage ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_original_Flex_four_same_owner_arrays_equal_pure_phase RectangularH3.Backwards107.YearEnd.actual_original_Flex40_ready_iff_pure_executable_same_owner_phase_endpoint || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28;fi
if test -f ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.olean && test -f ActualOriginalFlex40AllFourPhysicalOwnerArraysExactFixedRemainderAffineDec28.actual-K-accepted;then run_stage ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_Flex_fixed_phase_middle_nonflow_guards_from_lower_ready RectangularH3.Backwards107.YearEnd.actual_Flex40_every_integral_middle_ready_in_true_fixed_remainder_phase || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28;fi
if test -f ActualOriginalExpectedRankTopAndDeficitIffEveryTrueEuclideanPhaseDec28R2.actual-K-accepted && test -f ActualOriginalFlex40ReadyIffPureExecutableSameOwnerPhaseEndpointDec28.actual-K-accepted && test -f ActualOriginalFlex40EveryMiddleOwnerPhaseReadinessFromActualEndpointsDec28.actual-K-accepted;then run_stage ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_Flex_ready_every_true_original_finite_rank_phase_from_two_pure_endpoints RectangularH3.Backwards107.YearEnd.actual_Flex_physical_ready_bool_for_all_original_middle_ranks_from_two_pure_endpoints || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28;fi
if test -f ActualOriginalFlexReadyEveryTrueFinitePhaseFromTwoPureEndpointsDec28.actual-K-accepted && test -f H3ExactOriginalFinitePhaseWindowForTrueNativeAndExternalBoxBoundsDec28.actual-K-accepted;then run_stage ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28 H3-FBFC-Native-Phase-Actual-Ready-ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_finite_paid_phase_window_supplies_original_physical_ready_for_every_numeric_point || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFinitePaidPhaseWindowExactNativeFlexClassifierDec28;fi

printf 'NEW_NATIVE_PHASE_TO_PHYSICAL_READY_ACTUAL_K_TOTAL '; find . -maxdepth 1 -name '*.actual-K-accepted' | wc -l
