#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-w193-grouped-d7-streaming-m10'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-w193-gate66-d2.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic_Ring_Pi lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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

cat > requested-source-pins.json <<'SOURCE_PINS'
{
  "selected10_actual_load_only": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162243666744-H3-Exact-Only-Ten-Original-Four-Roster-Native-Data-ConstantInfo-Grafted-Kernel-Generated-Exact-Type-Independent-K-Dec29R1.tar.xz.b64.txt",
    "archive_sha256": "b8148fe5d4c041c1d587cb23c5e1f04898ed831dc5c820f31ecc945547a8ce53",
    "bytes": 20124,
    "raw_sha256": "b90092ef8a469d0a72565f834eb335f2e090f5473045f13c7ff724eabf634430",
    "raw_bytes": 48464,
    "members": 22,
    "git_blob": "53a638b31912aa697b557dda98a5fdf4145688d1"
  },
  "standard_table_exact_archive": {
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
  "retpath": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/",
  "selected10_commit": "464b558150416845f947d5605e1d6da3fcb8cc33",
  "grouped_descriptor": {
    "commit": "65ebdb1cb2d543e03ee4625df01727e325b237e9",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-Next-Source-Only-Pins-Grouped-Exact-Archive-Restore-Descriptor-Dec29.json",
    "sha256": "14e7581674d50a642922233477cb4901d1aaee890f6bed4b45a6c3183c784e83",
    "git_blob": "9bf316ad673d7296258c0a4fd99580542f009662"
  },
  "new_stock_direct_pins": {
    "source": {
      "Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean": "1305c143ee5528281992dc083faa3c881c2e7c0f3d09b127de4f58987182d1f2",
      "Mathlib/Algebra/Order/BigOperators/Group/Finset.lean": "6a8daafb9e3b8b6ac48a696661c99a2d10dce57f48907ae18280914bf0ac639f",
      "Mathlib/Tactic/NormNum.lean": "dca9500572c6d887000f3de17c7145b53bf35233afc1ad8026cca908cec7a2fe",
      "Mathlib/Tactic/Ring.lean": "d3ef5c49ebbd1108ce3f935e5ad95485e143abf02f28c027dba4bb6f3be8196e"
    },
    "facets": [
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.ilean",
        "sha256": "e22046cb8e85f479788d5df4f0dad80173dd099b796fc4fa773004b88e022910",
        "bytes": 124813
      },
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.ir",
        "sha256": "472afc291f24913d5ecdb3958bf7ae1591aed31a74035e912be742bf7f75d65b",
        "bytes": 2024
      },
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.ir.sig",
        "sha256": "5a0fabb0dcfc621a6a0711b30bd9985bf12bd2de1f2d42329864fb4b70b10d17",
        "bytes": 176
      },
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.olean",
        "sha256": "5b6daf8fb8a469491a156cf9cee931c7f13411a4b9193bf4dc2d40d23d79f615",
        "bytes": 520368
      },
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.olean.private",
        "sha256": "62523c7921b5f7d260902141d4618725adebe90dbd560eb22177b93948874357",
        "bytes": 2146696
      },
      {
        "module_facet": "Mathlib/Algebra/BigOperators/Group/Finset/Basic.olean.server",
        "sha256": "59e74bba43ce1a31747f84db55ed158bf18203fbad73c3230fb423ad6d2c6fd0",
        "bytes": 71288
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.ilean",
        "sha256": "d96693c8bfa86ea556aac9293c3436ab29be7d06756e52a5013c0b5f316e495b",
        "bytes": 88260
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.ir",
        "sha256": "a02f0ae09d790dff153930c3204adf009eafc7652fd7a6999820362f2432fa72",
        "bytes": 3112
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.ir.sig",
        "sha256": "bb0b8a0861e88bb1d3a8f4f83cc8ba8433219ec39d75b6aba046e4dc40ac77eb",
        "bytes": 176
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.olean",
        "sha256": "deef5869524e749a7fdc811e9a0860b9174a143f204eea0b345adf2dab511987",
        "bytes": 320696
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.olean.private",
        "sha256": "e2b84d31ef49c2cc43f8ece0dd55c332fc2e3c944b49604395b689acbae2f65b",
        "bytes": 850872
      },
      {
        "module_facet": "Mathlib/Algebra/Order/BigOperators/Group/Finset.olean.server",
        "sha256": "c7146815ef84e729d71e7e6f2ffeb197ef85a4bb7e3c49b2ec45f5755d2e4fb4",
        "bytes": 39656
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.ilean",
        "sha256": "192caaa550d2dd1c0f71c441e4343ac02a7c13273dd6df9f485ed261c6ba9940",
        "bytes": 688
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.ir",
        "sha256": "ba2d197a51ea005f3d859e5d35f41ac6e2257e689b53e63c09fdb26a76a6989e",
        "bytes": 2616
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.ir.sig",
        "sha256": "5a7de2d0a0b378101fb9795625fa5b935d4c97f03484a6888bf6a0733034e397",
        "bytes": 176
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.olean",
        "sha256": "f6be00ff19229f44a6a58dff006a3896f6da3dee197d730fb566889c0c532843",
        "bytes": 2752
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.olean.private",
        "sha256": "908fb0befbb276aa69fcedcde2d67f0637fa6ae5da66f25ce6bd324969066170",
        "bytes": 96
      },
      {
        "module_facet": "Mathlib/Tactic/NormNum.olean.server",
        "sha256": "fe5b9176fcdae5fcffbadb8f9d0e101a21897e79fde0dd4a0af104f2b7711a70",
        "bytes": 96
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.ilean",
        "sha256": "8a546e6bc89641f348f2d872ad598114ecb9f67a414b9b68334f8ddd6e8b447a",
        "bytes": 371
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.ir",
        "sha256": "473553b41a17f3804802255facd6886b6f51489b84ecc2005f018ff696fefeb5",
        "bytes": 1768
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.ir.sig",
        "sha256": "af1133bd890c198404b00bd0baef4be382035f2c483bbe6b70edfc7772c0a888",
        "bytes": 176
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.olean",
        "sha256": "0d6d9cfc5fb5f47b125e7a85bb0126257337c279edd7a735f4c5aaf810e38061",
        "bytes": 1904
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.olean.private",
        "sha256": "7e39e83ea7bd126e9f6dd9fbf87a77d58924ea51a23dff9884251c4669f3d6d8",
        "bytes": 96
      },
      {
        "module_facet": "Mathlib/Tactic/Ring.olean.server",
        "sha256": "21fb3bb2a5de82b01b2839105770785b3e9906077cac4b4b178ef663056e8456",
        "bytes": 96
      }
    ]
  },
  "grouped93_source": {
    "archive": "H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz",
    "bytes": 109720,
    "sha256": "fa0d61cfa967bf7cf5901034b67fcedeefe0aef258848dae12a11ccb4e3a415d",
    "library_file_id": "libfile_fde3_f-19ac9b7910b48191a2ee38095febef1d_d793ecd50af08191a0a41d7e23b43661",
    "file_id": "file_00000000601c9212b9ec0b62b3ab71fe",
    "encoding": "ordered independently base64 encoded raw parts",
    "parts": [
      {
        "name": "H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part000.b64.txt",
        "bytes": 32768,
        "sha256": "72c615beb272a249c5493973c726148848754ed1ae6da8bb89c40a717c79c4ed",
        "encoded_bytes": 43693,
        "encoded_sha256": "b21fa61bbafa965ae3c294fdf9cf790c65d028b0e96e5bd04e6fcc000443232b",
        "git_blob": "9862a91d8541465cb99e6e6d7f2d0bc901b7e331",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part000.b64.txt"
      },
      {
        "name": "H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part001.b64.txt",
        "bytes": 32768,
        "sha256": "3e8aee2541515a1eeb3d7f3bd5a6a98d2be82966ef41a78896219041c6e2b9de",
        "encoded_bytes": 43693,
        "encoded_sha256": "0749a89936f4c902c7039aa721e7fa346365e6cb11e93241ef3655ae93d8cf3c",
        "git_blob": "af382f20a0af9d46c4a6f1d677c4fb64bfbc5390",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part001.b64.txt"
      },
      {
        "name": "H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part002.b64.txt",
        "bytes": 32768,
        "sha256": "fcbe22eb2847e2cc42281925baf486cd33440ca7f2ce4c9e641f8717994f4f10",
        "encoded_bytes": 43693,
        "encoded_sha256": "38e53171f84321c8ee7a059804dd5706c691caf40e0d54a24fa4c8f7ab0a4018",
        "git_blob": "b0da43107fd454743753cd7fb12f543daa4c6831",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part002.b64.txt"
      },
      {
        "name": "H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part003.b64.txt",
        "bytes": 11416,
        "sha256": "26252951e32d193f08c932802f201c94e5ab74f38089a6911842007e679aca48",
        "encoded_bytes": 15225,
        "encoded_sha256": "81668e5ad7ef3c781308b6d27ef70182f614eb2db7c3ba11e37efccd2ab2f928",
        "git_blob": "13f97e20f1ae819d983475e4e1a8c771de3b1e62",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-ActiveGrouped0411-Implies-ThirdExactGrouped0031-Same-Owner-Budget-Exact-Source-Only-Dec29.tar.xz.part003.b64.txt"
      }
    ]
  },
  "grouped_slack_source": {
    "archive": "H3-Original-W193-ThirdExactGrouped0031-Exact-Signed-Rounding-Slack-AllOwner-Cap-FA113-Same-Literal-Body-Source-Only-Dec29.tar.xz",
    "bytes": 4964,
    "sha256": "a8f848c94c685b219d0d752eee832da206ddc33ab387f79abf4eb5bef5012fe7",
    "library_file_id": "libfile_fde3_f-9120991995708191a4feaec0ecae6d92_d793ecd50af08191a0a41d7e23b43661",
    "file_id": "file_00000000df1c91f7bd1d87bc843c344b",
    "encoding": "base64 text",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-ThirdExactGrouped0031-Exact-Signed-Rounding-Slack-AllOwner-Cap-FA113-Same-Literal-Body-Source-Only-Dec29.tar.xz.b64.txt",
    "blob": "e6d3002ec0a98c14921d5f6c7672a436c68b7a48"
  },
  "grouped93_raw_pins": {
    "EarlyGroupedGate0411.olean": "c4ccc0ad4fd23dd0f13f33d9bbcb84b86a15da6a8f5e4dd7458646bc5396f19d",
    "ThirdPhysicalGroupSourceValid0031.olean": "9ce9ad89ed64e9027fb8f1b7d4ebe40f500d6fe4d797750d383186ccfd9252e1"
  },
  "grouped93_proof_source_import_only": {
    "old_sha256": "e1a05d890c9d77cb29c547425a9fb2bd033a31875b942114b974e3ae6f3b3e44",
    "new_sha256": "21971cfadc418b75e435e7ad033484dd9787f68d4a1a2596e98f9b307db55a9b",
    "added_import": "Mathlib.Algebra.Order.BigOperators.Group.Finset"
  },
  "audit_presentation_only_after_D1_observed": [
    {
      "name": "AuditActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29.lean",
      "old_sha": "0a29bd06d56e8cab9c8047980c5e30ac2c9cf05eddc61a65732b0db3ad913082",
      "new_sha": "c64b59829290aa2afc4137cb3d20d667a9dd9ff24b4f60ffe65b41e8ce7e486d"
    },
    {
      "name": "AuditActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29.lean",
      "old_sha": "bc11536f231132acf7c9affb8cec95c05d4302030ac771adc8ad2a29eb373609",
      "new_sha": "8dbfdc65c6f0e5e976ef622fbba47854fb3f06cbf176e4db7a46bb0c27c47e28"
    }
  ],
  "minimal_mul_sum_fixed_stock_closure": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-D2R2-Exact-Minimal-MulSum-RingFinset-Fixed-Header-Closure-Dependency-Facets-Source-Only-Dec29.tar.xz.b64.txt",
    "bytes": 244244,
    "sha256": "8565fa86f0ca429bd7adac0f2f434d70af3659a2fb2563f431cad3fddcb5c851",
    "blob": "7097d9e1f4e64d3b1c62c086c8150ac93a71cb3b",
    "members": 6,
    "source_files": 786,
    "facets": 4716
  },
  "observed_minimal_ring_import_only": {
    "name": "ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29.lean",
    "old_sha": "424bc2fdc29b6436a1f6582224e5b77330969c653498adceb08f72ba183181eb",
    "new_sha": "0303ef7f2d543ae6f61bf2344d2c641c546349bed83bfa61d5a088ff6f822a40",
    "added_import": "import Mathlib.Algebra.BigOperators.Ring.Finset"
  },
  "Scope4_exact_original_provider": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-D3AScope4-Original-Unique-Scope-Raw-Provider-Exact-FullCI-Compared-Original-Grouped6-Local-Dependency-Metadata-Dec29.tar.xz.b64.txt",
    "blob": "07d625c753e7c8a1e2d335539874136efb72a382",
    "bytes": 47348,
    "sha256": "4b4ba551bf6bad4e672ce2954214c76526e0fc2bd73fdc0187f561b51eb7fe7a",
    "members": 7,
    "raw_file": "ThirdOfficialAfterRestored387Ends.olean",
    "raw_bytes": 156624,
    "raw_sha256": "4a0c2ec64ad4a464ba0fad15cccf89b6825e1ca3046ed1d32888ac9ba2fb7fcc",
    "exact_target": "RectangularH3.Backwards107.Scope"
  },
  "D3A_actual_original_selected6_load_only": {
    "commit": "9ddcf2ab39af42392558d93f2826a5360900c7cf",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162338015865-H3-W193-Exact-Original-Grouped93-132-Six-Data-Kernel-Generated-Type-IndK-Dec29D3AScope4.tar.xz.b64.txt",
    "bytes": 34996,
    "sha256": "abbd2057cedd73ffa1c50d94d76086320cc5db95ce4d0f90ae10e3874930aafc",
    "blob": "79ff9564e5d829531498c106da1228411b916b7c",
    "members": 27,
    "module": "SelectedExactOriginalGroupedBudgetAndThirdGroupedDec29",
    "raw_bytes": 34320,
    "raw_sha256": "21bf18567f6dbf8167df127bf757475bab8e2f96c0cc2287e21da98588e76692"
  },
  "D3A_split_new_source_only": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-D3A-Exact-Split-Original-93-Four-And-132-Signed-Slack-Seven-Separate-Dependency-Units-Source-Only-Dec29.tar.xz.b64.txt",
    "bytes": 10548,
    "sha256": "b7f3248ef9368543ab7fb5e6d984b1a023c1cfbd7f579790f1eedbe7584f2809",
    "blob": "8a4d9768978a04e70bf34c45979a973d6cdd4aa4",
    "members": 18,
    "modules": [
      {
        "module": "ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29",
        "namespace": "RectangularH3.Backwards107.OriginalActiveToThirdExactGroupedDec29",
        "names": [
          "actual_original_owner_charge_le_its_same_grouped_quota_dec29",
          "original_active_min_chunk_pays_exact_third_integer_blocks_dec29",
          "actual_original_active_grouped_Hit_implies_third_exact_grouped_Hit_dec29",
          "actual_original_third_exact_grouped_nonhit_consumes_active_grouped_nonhit_dec29"
        ],
        "source_sha": "2190bc27b1b5a5ff18d666e45cc413a547dbc6fc6bb61422996f04b2b7e35bfb",
        "audit_sha": "c64b59829290aa2afc4137cb3d20d667a9dd9ff24b4f60ffe65b41e8ce7e486d"
      },
      {
        "module": "ActualOriginalThirdGrouped0031LiteralBodyDefinitionsDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "actual_original_third_exact_grouped_Hit_defeq_all_literal_owner_data_dec29"
        ],
        "source_sha": "1454db114907e29b666651f8ce37639502954084b569cf25dacc7f1b52529203",
        "audit_sha": "32291307a81d53d61d3546d0ffbbc2dbd1dae7a241c57753b01ed5ff067d1344"
      },
      {
        "module": "ActualOriginalThirdGrouped0031WeightedFubiniDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "original_weighted_grouped_quota_total_is_same_original_weighted_owner_total_dec29"
        ],
        "source_sha": "497a625fdd7ccee02507922471c7c376e919437dda7aa999105510576fbafc3e",
        "audit_sha": "14ab432b9c1c94b6e639733a318a9a9fa7e9e43c210aa3b9ce93fea819038aca"
      },
      {
        "module": "ActualOriginalThirdGrouped0031SignedTotalDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "actual_original_third_grouped_signed_excess_total_is_exact_rank_rounding_slack_dec29"
        ],
        "source_sha": "7f1052935b53333931daa4c1b477f06f9bdff79ff7a6590b4e07eaeac7efa574",
        "audit_sha": "66790d6ca21ef956bbc16dfae8f3fbe690ed443a93d556b058492d8208623369"
      },
      {
        "module": "ActualOriginalThirdGrouped0031ReceiverDeficitDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "actual_original_every_third_grouped_receiver_lower_deficit_le_exact_slack_dec29"
        ],
        "source_sha": "5e0bb9b9dcd635b0f787d61f39fabd640720ddd64ce8503f4abefda4388b6e25",
        "audit_sha": "4d9aa7e65ae9c400b7d0b65a568f92d16d43df388593acec6eba458b6ab1c252"
      },
      {
        "module": "ActualOriginalThirdGrouped0031OwnerMarkCapDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "actual_original_third_grouped_owner_mark_count_obeys_signed_slack_cap_dec29"
        ],
        "source_sha": "40d470f4620e8deb72d82eb199237f286fc64eedcb7dd284f09cc7fc4e4f262f",
        "audit_sha": "4c9ba4370942a1d068155a9ed174192bb8b36919d2d2164a4c72950cfe884e8c"
      },
      {
        "module": "ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29",
        "namespace": "RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29",
        "names": [
          "actual_FA113_original_third_grouped_whole_witness_forces_owner_M_at_most_10_dec29",
          "actual_FA113_third_exact_grouped_Hit_iff_same_literal_body_and_M_cap_dec29"
        ],
        "source_sha": "140f98a405a08dcd68f50a7e09ab45743a6a7a0c81f0feee88f5e379f5be8ba8",
        "audit_sha": "f7fbc115101dbff0b0eb143922b77d4530c2e3960c0d8f26c76058274bc8d649"
      }
    ]
  },
  "D3A_actual_93_four_load_only": {
    "commit": "5f4d0f269bed3256f2f245221be957f5dbc15335",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162344324046-H3-W193-D3ASplit-ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
    "bytes": 92680,
    "sha256": "5cc7f072abf57da52d11861fd87b0e3703f4a3d5ade0591e7a9954d95fa0fb63",
    "blob": "c49707ebe8821097d3cc2f5edb370736552875aa",
    "members": 30,
    "module": "ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29",
    "raw_bytes": 248760,
    "raw_sha256": "31c82a217bab9898cc9a921aed1b140fb7a83db470acebe7b88bc1a1cd46ba6c"
  },
  "D3AsplitR2_observed_two_unit_repairs": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-D3ASplitR2-Observed-ProofOnly-W-Noncomputable-And-Fubini-IfTrue-Exact-Two-Unit-Repair-Source-Only-Dec29.tar.xz.b64.txt",
    "bytes": 4576,
    "sha256": "9f2a6882f12731013acf7e9e3454bbd01264f3cd47db46d6ca862c0137b94531",
    "blob": "eea409068e9c5feb56701ce4041142b0fbfe384d",
    "members": 7,
    "exact_two_repairs": [
      {
        "name": "ActualOriginalThirdGrouped0031LiteralBodyDefinitionsDec29.lean",
        "old_sha": "1454db114907e29b666651f8ce37639502954084b569cf25dacc7f1b52529203",
        "new_sha": "4b201fdb9b9555499b62a3ade56af9be5d5fe1604a118fb04eac40040d2b2e5e",
        "old": "def originalGroupedW",
        "new": "noncomputable def originalGroupedW"
      },
      {
        "name": "ActualOriginalThirdGrouped0031WeightedFubiniDec29.lean",
        "old_sha": "497a625fdd7ccee02507922471c7c376e919437dda7aa999105510576fbafc3e",
        "new_sha": "c6990552440f159001dfda15c1fbb305ca2f2458d444f74e78e8f206ec28a127",
        "old": "      simp only [mul_ite,Nat.mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_pos rfl]",
        "new": "      simp only [mul_ite,Nat.mul_zero,Finset.sum_ite_eq,Finset.mem_univ]\n      rw [if_pos True.intro]"
      }
    ]
  },
  "LiteralBody_actual_load_only": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162349600630-H3-W193-D3ASplitR2-ActualOriginalThirdGrouped0031LiteralBodyDefinitionsDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
    "bytes": 40924,
    "sha256": "9272efecf7e7283b1971f0c07ae8c7cafd9f684084cf573780324b0d609a5d81",
    "blob": "dc1a6fbac09bf41045054a3536b6eff1ae0baa56",
    "members": 35,
    "module": "ActualOriginalThirdGrouped0031LiteralBodyDefinitionsDec29",
    "raw_bytes": 60416,
    "raw_sha256": "f2518028e23cfccd56eebf801d44881a213f963bea025b50f458bf146eb017a8",
    "source_sha256": "4b201fdb9b9555499b62a3ade56af9be5d5fe1604a118fb04eac40040d2b2e5e",
    "commit": "1d6a1dd0b2b42227819079e3419fe00ce8f86066"
  },
  "four_core_actual_load_only": {
    "commit": "464b558150416845f947d5605e1d6da3fcb8cc33",
    "module": "ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
    "bytes": 188352,
    "sha256": "25ee1d49ab75e5c26878953f5c5d852b297d90897084a5edbff858d96be6768b",
    "blob": "550c95e138c716ee5329ad247250d4f535b6a683",
    "raw_bytes": 856240,
    "raw_sha256": "ea85bfa8003ee36bfaf1bc7ac63d5fc3ce443e181ea40d77230d9f4b3040bfc3",
    "source_commit": "464b558150416845f947d5605e1d6da3fcb8cc33",
    "members": 19,
    "types": 8
  },
  "independent_normalform_exec_hall_source": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-Original-132-Independent-Literal-NormalForm6-Executable3-Hall3-Exact-Minimal-Split-And-Fixed-FinPi-Closure-Source-Only-Dec29.tar.xz.b64.txt",
    "sha256": "80c97dde3e48f82848ea0cb07b7c53756fda3d7ab67d2f37d946f67cf47d2ce0",
    "blob": "7b5b26a58d89256bc63dafa924fef3d52043576a",
    "bytes": 263364,
    "members": 16,
    "modules": [
      {
        "module": "ActualOriginalThirdExactGrouped0031ExactFiniteOwnerLabelNormalFormDec29",
        "source_sha": "501aa88975fcabb3c8a53ca75196539149b0995a4ff470637fef3bf611597af9",
        "audit_sha": "e3bb226f36fadb1b5b682e5b895bbefae118c692a7d6063bd7903671518c3417",
        "names": [
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.original_grouped_quota_equals_literal_natural_label_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.original_natural_grouped_quota_zero_outside_literal_label_domain_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.original_weighted_finite_sum_unchanged_by_only_zero_padding_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.exact_original_grouped_sums_invariant_under_same_owner_natural_label_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.actual_original_third_grouped_body_transport_same_owner_label_values_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29.actual_original_third_exact_grouped_Hit_iff_fully_finite_owner_matrix_dec29"
        ]
      },
      {
        "module": "ActualOriginalThirdExactGrouped0031ExactExecutableFiniteBoolDec29",
        "source_sha": "15ebb0b157d4a1b7580e0d70506f8ad95c9e32c0e8d4ed457fd04e03009d0c8c",
        "audit_sha": "3fb8ea743ddea2d0dce3d3b7ebf085a01d51f031fa07c9611d107ef76a39049b",
        "names": [
          "RectangularH3.Backwards107.OriginalThirdGroupedExactExecutableFiniteDec29.actual_executable_third_grouped_body_iff_same_original_body_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactExecutableFiniteDec29.actual_finite_executable_grouped_witness_iff_fully_finite_original_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactExecutableFiniteDec29.exact_original_third_grouped_Hit_bool_iff_native_original_predicate_dec29"
        ]
      },
      {
        "module": "ActualOriginalThirdGroupedExactWeightedHallWithoutSignedTotalDec29",
        "source_sha": "da154a6a5c9894dfc49674fb42c3db37563ba51ad450e94e0949dac42c940729",
        "audit_sha": "e2d6c34ffa64d4476a22c95f507f70aaddbc98e4fa2f61c8bd899d9563f1ebee",
        "names": [
          "RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29.original_grouped_quota_any_weight_total_matches_same_original_owner_sum_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29.actual_original_third_grouped_positive_quota_implies_actual_receiver_weight_cap_dec29",
          "RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29.actual_original_third_grouped_weighted_Hall_necessary_every_threshold_dec29"
        ]
      },
      {
        "module": "ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29",
        "source_sha": "fff46c0cdc4615bcda7398d205c085be94bed2093c1689a67aa9c78c084c5298",
        "audit_sha": "a9c03ee356bed034de2f8c3f8e9f10546cd818d90c9f408fdd1865481a21e4d3",
        "names": [
          "RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29.actual_original_third_grouped_total_negative_lower_mass_le_exact_signed_slack_dec29"
        ]
      }
    ],
    "finpi": {
      "source_files": 839,
      "facets": 5034,
      "new_facets": 276,
      "files": {
        "fin-pi-closure-sources.tsv": "4c1e2b4cf6244dc5611eebf10720603397170dbe775f21fe9cfe83d211e9adea",
        "fin-pi-closure-facets.tsv": "7e38aca9a1a26dda7628f566ac5d0b580509cac4cbc13d473d37bc6f627a0ffe",
        "fin-pi-closure-import-graph.json": "204c9a5c1582180f1e25e01ba1f0d6cbcd74a6a5577881a5788a8e5ea13ac3d6",
        "fin-pi-only-new-facets.tsv": "6d0bb7d89e0ea5c9d6007e70de5da9000a210816d2ac1743404024528f4eee4e",
        "fin-pi-static-closure.log": "7c2f0a08f36674b874027cd570d63a8c41d177d7785bb5a83631bc9d8c4f7c9a",
        "source-split-exact-import-only-original-sha.json": "e73736d7e8c47c6195a3316102222a0521c8df9a6807a29dfc57a40eb6c29143"
      }
    }
  },
  "D4R2_only_observed_range_and_Hall_args": [
    {
      "name": "ActualOriginalThirdExactGrouped0031ExactFiniteOwnerLabelNormalFormDec29.lean",
      "old_sha": "501aa88975fcabb3c8a53ca75196539149b0995a4ff470637fef3bf611597af9",
      "new_sha": "aa9d1b67b54b05fca9809d37e8c1340fe72fe680b199c37fc93f022020db07e2",
      "pairs": [
        {
          "old": "      simp only [original_grouped_quota_equals_literal_natural_label_dec29,Fin.sum_univ_eq_sum_range]\n  have s2:",
          "new": "      simp only [original_grouped_quota_equals_literal_natural_label_dec29]\n      exact Fin.sum_univ_eq_sum_range (fun t:Nat=>F t (quotaAtNaturalLabel d A t g)) n\n  have s2:"
        },
        {
          "old": "      simp only [original_grouped_quota_equals_literal_natural_label_dec29,Fin.sum_univ_eq_sum_range]\n  rw [s1,s2]",
          "new": "      simp only [original_grouped_quota_equals_literal_natural_label_dec29]\n      exact Fin.sum_univ_eq_sum_range (fun t:Nat=>F t (quotaAtNaturalLabel d' A t g)) m\n  rw [s1,s2]"
        }
      ]
    },
    {
      "name": "ActualOriginalThirdGroupedExactWeightedHallWithoutSignedTotalDec29.lean",
      "old_sha": "da154a6a5c9894dfc49674fb42c3db37563ba51ad450e94e0949dac42c940729",
      "new_sha": "53dd127ab1e56f2ac8cdd39548a223e9ae33b03744f6953701f228132a5b365f",
      "pairs": [
        {
          "old": "      simp only [mul_ite,Nat.mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_pos rfl]",
          "new": "      simp only [mul_ite,Nat.mul_zero,Finset.sum_ite_eq,Finset.mem_univ]\n      rw [if_pos True.intro]"
        },
        {
          "old": "    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)",
          "new": "    Finset.single_le_sum\n      (f:=fun k:Fin n=>(k.val+1)*((RectangularH3.Backwards107.groupedQuota0411 d A k g+e-1)/e))\n      (fun k _=>Nat.zero_le _) (Finset.mem_univ j)"
        },
        {
          "old": "      rw [original_grouped_quota_any_weight_total_matches_same_original_owner_sum_dec29 M d A row w]\n      rfl",
          "new": "      rw [original_grouped_quota_any_weight_total_matches_same_original_owner_sum_dec29 M d A row w]"
        }
      ]
    }
  ],
  "old_actual_pure8_restore_only": {
    "commit": "56efcec079b8523f15160d81837084553bd7cc0d",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-R2-20261229-H3-Original-Four-Roster-Actual-Eight-Canonical-AllOwner-Finite-Scalar-Equivalences-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt",
    "bytes": 154572,
    "sha256": "5c2d4392b7ec7c8370ed339985e3a3979eed9b97b6ada854ef340ed4afb0849b",
    "blob": "fdfa0e7327de2f2cd78f7aa2812e97ec9d2f860d",
    "module": "H3OriginalRosterExactCanonicalAllOwnerWitnessEliminationDec29",
    "raw_bytes": 544064,
    "raw_sha256": "c0d7cf0326408be8140761d592f1a4778e55328c18c8ebdf1d76b6116c8c06eb",
    "members": 20
  },
  "D4R2_normal_Hall3_and_signed_total_dependencies_load_only": [
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162366567546-H3-W193-D4R2-Independent-ActualOriginalThirdExactGrouped0031ExactFiniteOwnerLabelNormalFormDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 142932,
      "sha256": "a280386f470bd482c6c9b5c64185d2793f7504ee6431e3ebfdd096a024a4a2e5",
      "blob": "da6c3d36d4d85257a7ada920f8ec1d4327facc81",
      "module": "ActualOriginalThirdExactGrouped0031ExactFiniteOwnerLabelNormalFormDec29",
      "raw_bytes": 419816,
      "raw_sha256": "d6db82447f7461530ac6b42520f669910b05a7d53125b623d0af08501ed00e7e",
      "source_sha": "aa9d1b67b54b05fca9809d37e8c1340fe72fe680b199c37fc93f022020db07e2",
      "members": 40,
      "types": 6
    },
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162366567546-H3-W193-D4R2-Independent-ActualOriginalThirdGroupedExactWeightedHallWithoutSignedTotalDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 104792,
      "sha256": "dd3e2a51c6755f7f98e1ac7777b4e5e6bd640ef874553d35f0700e1ce562ca93",
      "blob": "0cb547f898dec1ad9d614ca5125cbb52e0701156",
      "module": "ActualOriginalThirdGroupedExactWeightedHallWithoutSignedTotalDec29",
      "raw_bytes": 262288,
      "raw_sha256": "aa5a42e731740cc5a01bdf9ebb9b03ee8d9ff34a5f91e51b1297da0c42d0d4d2",
      "source_sha": "53dd127ab1e56f2ac8cdd39548a223e9ae33b03744f6953701f228132a5b365f",
      "members": 40,
      "types": 3
    },
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162349600630-H3-W193-D3ASplitR2-ActualOriginalThirdGrouped0031WeightedFubiniDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 39936,
      "sha256": "709228eac7ffb3988ccace7b988823672b0fc547dfa0bdf93e3f9c9cae849344",
      "blob": "bad2625d563c51928d0c30201d1f73c93ccc7d0d",
      "module": "ActualOriginalThirdGrouped0031WeightedFubiniDec29",
      "raw_bytes": 45944,
      "raw_sha256": "2ebedc073012d3985d54f212d960d11947108b5b856bb641be82ad8c2651f06d",
      "source_sha": "c6990552440f159001dfda15c1fbb305ca2f2458d444f74e78e8f206ec28a127",
      "members": 35,
      "types": 1,
      "commit": "1d6a1dd0b2b42227819079e3419fe00ce8f86066"
    },
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdGrouped0031SignedTotalDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 116452,
      "sha256": "4ef96b105e2d54560c7da69e78d402601c354c631e6a40a7b5834b4fb88226ec",
      "blob": "35ae91b858dc30e2dca6503cc8538a61556caaf0",
      "module": "ActualOriginalThirdGrouped0031SignedTotalDec29",
      "raw_bytes": 331944,
      "raw_sha256": "4d128e47f9caf01f1b7211df40763a1e068738be82c9b166d8b2e08dbb2721d9",
      "source_sha": "04dd56d3db965bdddef44a3909bfda229f1349ccb5efc28653c5da1b6b8cf6ca",
      "members": 38,
      "types": 1,
      "commit": "7e5484ac78ca335fd319629469957b49fc4a47be"
    }
  ],
  "D5_actual_pure_cyclic_M_and_max4_load_only": [
    {
      "commit": "168a91c70e6fb404a9916116c7d9cdbc4a89f27a",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Pure2-Complete-Bounded-Sequence-Enumeration-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "module": "H3ExactFiniteCyclicOwnerMarkEnumerationDec29",
      "bytes": 103104,
      "sha256": "d531acf7bf08ab7e6e076eed5e780af79164c45e66dfe0086cf6d488230cd0aa",
      "blob": "062c54bf5206e04546013a09f5c22778701dfe25",
      "members": 13,
      "types": 2,
      "raw_bytes": 389728,
      "raw_sha256": "7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba"
    },
    {
      "commit": "168a91c70e6fb404a9916116c7d9cdbc4a89f27a",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Indexed1-Same-Vector-Neighbors-And-Last-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "module": "H3ExactFiniteCyclicOwnerMarkListFromIndexedDec29",
      "bytes": 25408,
      "sha256": "d6ee930dda791487fd45ee6ede5d7194937145b35b9eab981aaadf74b328fd87",
      "blob": "1bdcdd48e247877ea5b449de81687801a27d5076",
      "members": 13,
      "types": 1,
      "raw_bytes": 78968,
      "raw_sha256": "5503fc56c39c87477f5810136548aea06df4a673e9d26cc8e34adb835db57f0b"
    },
    {
      "commit": "d5175140e9dd688282785a3a0bb2cb4099c4c9d9",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Actual-MaxFirst-Cyclic-M-Exact-Complete-Enumeration-Iff-Original-And-Max-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "module": "H3ExactCyclicOwnerMarksMaxFirstPruningDec29",
      "bytes": 36176,
      "sha256": "11c1b30be4a27735b94f1ac37b9f260cebcd72acf25fa01355abeb37251473ff",
      "blob": "ba503a15e1482ec723082ef5ecebc76cfe5d51de",
      "members": 13,
      "types": 1,
      "raw_bytes": 127120,
      "raw_sha256": "203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a"
    }
  ],
  "D5_actual_original_native_cyclic_sources": [
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-ThirdGrouped132-Exact-Cyclic-Owner-Mark-All-List-Complete-Enumeration-And-Native-Coverage-Pure3-Native5-Source-Only-Dec29.tar.xz.b64.txt",
      "commit": "168a91c70e6fb404a9916116c7d9cdbc4a89f27a",
      "bytes": 5676,
      "sha256": "e3c734ef7d7f71126576677ddffe1554acfa4c08828f372c9dde57c768cafbe1",
      "blob": "e475d16f55d280c334db188de046b04002692cb5",
      "members": 7,
      "module": "ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29",
      "source_sha": "fe877235e9e9f60aca80d4b19f53bb50087790d5d5cdce64574fe6c3a04f2cd6",
      "audit_sha": "ab8142043991b42a462186389f8e5f44050093521c4bb1a56acfd726437d82c3",
      "names": [
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29.original_third_grouped_forward_pair_OK_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29.original_third_grouped_witness_same_M_lies_in_complete_cyclic_mark_list_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29.originalM_from_same_ofFn_is_literal_original_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29.actual_original_label_equal_same_list_forced_label_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29.actual_original_grouped132_nonhit_of_all_exact_cyclic_mark_list_certificates_dec29"
      ]
    },
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-ThirdGrouped132-Exact-Native-Same-AllOwner-Cyclic-Relabel-And-MaxFirst-Complete-Reduction-Pure1-Native3-Source-Only-Dec29.tar.xz.b64.txt",
      "commit": "9ddcf2ab39af42392558d93f2826a5360900c7cf",
      "bytes": 4188,
      "sha256": "e850ec553f3f6024d4341ab21fa4b759bd806fa6c8b821855cae951be9721911",
      "blob": "9f319370e71781c5940a2b0606462065a5e20970",
      "members": 5,
      "module": "ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29",
      "source_sha": "fda735908bb796bd35cfafc8d39ee02d024beef201d0afbc9d11d120be9e800f",
      "audit_sha": "453685566b603425d6b25ca2710ca3cf88525d969cdef4521dbc58bcf4c68a6d",
      "names": [
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicRotationDec29.exact_original_cyclic_owner_relabel_preserves_all_grouped132_body_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicRotationDec29.actual_original_grouped132_witness_rotates_to_max_first_dec29",
        "RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicRotationDec29.actual_original_grouped132_nonhit_of_all_exact_max_first_mark_list_certificates_dec29"
      ]
    }
  ],
  "D5_actual_original_FA113_cap_dependencies_load_only": [
    {
      "commit": "1d6a1dd0b2b42227819079e3419fe00ce8f86066",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162349600630-H3-W193-D3ASplitR2-ActualOriginalThirdGrouped0031OwnerMarkCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 101764,
      "sha256": "eaeef3b13d73c10ab9dc367338a903a89221357fbc056bbb1ee52286a429ef9d",
      "blob": "5519e92b6237afe62423173d60fa17d24c71535d",
      "members": 35,
      "types": 1,
      "module": "ActualOriginalThirdGrouped0031OwnerMarkCapDec29",
      "raw_bytes": 280256,
      "raw_sha256": "dbd8447a55380be20910585c3c97c7dc81d927f2f2cab8a02c2358c722e61fa9"
    },
    {
      "commit": "7e5484ac78ca335fd319629469957b49fc4a47be",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdGrouped0031ReceiverDeficitDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 45616,
      "sha256": "c2034f8b646e6ff65cb2e041f746bd5015febc82094b298029902a87d6890921",
      "blob": "2d45d72c7ee90a54f526e10f67290006c55faad1",
      "members": 38,
      "types": 1,
      "module": "ActualOriginalThirdGrouped0031ReceiverDeficitDec29",
      "raw_bytes": 61384,
      "raw_sha256": "6d5dac5c993098426e556e00d8196134b00cfa37a1df6e7d7fe82ce3dd5ba6c3"
    },
    {
      "commit": "7e5484ac78ca335fd319629469957b49fc4a47be",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt",
      "bytes": 70448,
      "sha256": "5f5144e1a13e55bfb3edeb3761b7412c9abf30942d1921b953db67846e3c3941",
      "blob": "60d5790bbda49ec538210c693f2b1f3eab25241c",
      "members": 38,
      "types": 2,
      "module": "ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29",
      "raw_bytes": 154224,
      "raw_sha256": "851c958df7f53c3edb49f8402f1ddb749b6d612232ff7e955dc86e44de5b0e19"
    }
  ],
  "D5_exact_FA113_M10_final_consumer_source": {
    "module": "ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29",
    "source": "-- SOURCE ONLY exact original FA113 proof assembly interface.\nimport ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29\nimport ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29\nset_option autoImplicit false\nopen scoped BigOperators\nopen H3ExactFiniteCyclicOwnerMarkEnumerationDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactFiniteNormalFormDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicRotationDec29\nnamespace RectangularH3.Backwards107\n\n/-- No free original M/d/A relabel or mark cap parameter remains at FA113:\nthe genuine expected rank is 113, the accepted original signed slack\nforces every same-owner M_i\u226410, and the exact original cyclic symmetry\ngives the complete maximum-first mark list. The sole remaining premise\nexplicitly demands certificates for EVERY generated M, not sampled failure. -/\ntheorem actual_FA113_original_gate132_nonhit_of_every_exact_max_first_M10_list_certificate_dec29\n    (allLists:\u2200xs\u2208maxFirstClosedMarkLists 13 48 10 113 13,\n      \u2200A:Fin 13\u2192Fin 13\u2192Nat,\u00acExactOriginalThirdGroupedBody 13 48 113\n        (originalMFromMarkList xs) (originalDFromMarkList 13 xs) A):\n    \u00acthirdExactGroupedHit0031 13 13 48 := by\n  have rank:RectangularH3.expected 13 13 48=113:=rfl\n  apply actual_original_grouped132_nonhit_of_all_exact_max_first_mark_list_certificates_dec29 13 13 48 10\n  \u00b7 intro M n d A h\n    rw [rank] at h\n    unfold ExactOriginalThirdGroupedBody at h\n    obtain \u27e8hR,row,_,_,bm,ct,full,weights,_,_,hX\u27e9:=h\n    exact actual_FA113_original_third_grouped_whole_witness_forces_owner_M_at_most_10_dec29\n      M d A hR row bm ct full weights hX\n  \u00b7 simpa only [rank] using allLists\nend RectangularH3.Backwards107\n",
    "audit": "import ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107\n#check @actual_FA113_original_gate132_nonhit_of_every_exact_max_first_M10_list_certificate_dec29\n#print axioms actual_FA113_original_gate132_nonhit_of_every_exact_max_first_M10_list_certificate_dec29\n",
    "source_sha": "6a13599b707549b7b334812b18ef722d36fafdc4efec4a413fc15c65c4aaa93b",
    "audit_sha": "b6d4a661e1490ebecb42e950b90fc80337299839bcc2a000541629d36e7f9c98",
    "names": [
      "RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_every_exact_max_first_M10_list_certificate_dec29"
    ]
  }
}
SOURCE_PINS
python3 - <<'PIN_LOAD'|tee original-four-and-pure8-immutable-parent-check.log
import os,pathlib,json,hashlib,urllib.request,base64,tarfile,io,re
H=lambda b:hashlib.sha256(b).hexdigest()
p=json.load(open('requested-source-pins.json'))
def get(commit,path):
 assert re.fullmatch(r'[0-9a-f]{40}',commit)
 with urllib.request.urlopen('https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+path,timeout=100) as r:
  assert r.status==200
  s=r.read(2400000);assert len(s)<2400000
  return s
r=p['selected10_actual_load_only'];q=base64.b64decode(b''.join(get(p['selected10_commit'],r['path']).split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n='ExactSelectedOriginalFourRosterDataDec29';rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==21 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 assert 'ten_only_no_old_geometry; strict_generator; doCheck=true; exact_types; std3; independent_K' in z.extractfile(n+'.acceptance.log').read().decode()
 b=z.extractfile(n+'.olean').read();assert len(b)==r['raw_bytes'] and H(b)==r['raw_sha256'];pathlib.Path(n+'.olean').write_bytes(b)
 members={f:z.extractfile(f).read() for h,f in [row.split('  ',1)for row in rows]}
 pathlib.Path('selected-actual-parent-full-member-sha.json').write_text(json.dumps({f:H(data) for f,data in members.items()},indent=2)+'\n')
 print('ACCEPTED_ORIGINAL_SELECTED_TEN_LOAD_ONLY',n,len(b),H(b))
r=p['standard_table_exact_archive'];q=base64.b64decode(b''.join(get(r['commit'],p['retpath']+r['file']).split()),validate=True);assert H(q)==r['sha']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile(r['sums']).read().decode().splitlines();assert len(rows)==r['members']
 assert all(H(z.extractfile(n).read())==h for h,n in [row.split('  ',1)for row in rows])
 assert r['marker'] in z.extractfile(r['accept']).read().decode()
 n='complete-2601-proof-facets-pins.tsv';b=z.extractfile(n).read();assert H(b)==r['raw'][n];pathlib.Path(n).write_bytes(b);print('ORIGINAL_STANDARD_ONLY_FIXED_TABLE',H(b))


r=p['grouped_descriptor'];txt=get(r['commit'],r['path'])
assert H(txt)==r['sha256'] and hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['git_blob']
descriptor=json.loads(txt)
e=p['grouped93_source'];assert e in descriptor['archives']
pieces=[]
for part in e['parts']:
 b64=get(r['commit'],part['path'])
 assert len(b64)==part['encoded_bytes'] and H(b64)==part['encoded_sha256']
 assert hashlib.sha1(b'blob '+str(len(b64)).encode()+b'\0'+b64).hexdigest()==part['git_blob']
 q=base64.b64decode(b''.join(b64.split()),validate=True)
 assert len(q)==part['bytes'] and H(q)==part['sha256']
 pieces.append(q)
q=b''.join(pieces);assert len(q)==e['bytes'] and H(q)==e['sha256']
pathlib.Path('exact-W193-source.tar.xz').write_bytes(q)
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(rows)==13 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for n,h in p['grouped93_raw_pins'].items():assert H(z.extractfile('raw/'+n).read())==h
 print('ORIGINAL_W193_GROUPED_93_132_RAW_SOURCE_EXACT',len(rows),H(q))


e=p['grouped_slack_source'];assert e in descriptor['archives']
txt=get(r['commit'],e['path']);assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==e['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==e['bytes'] and H(q)==e['sha256']
pathlib.Path('exact-W193-slack-source.tar.xz').write_bytes(q)
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(rows)==3 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 print('ORIGINAL_W193_SIGNED_SLACK_SOURCE_EXACT',len(rows),H(q))

r=p['minimal_mul_sum_fixed_stock_closure'];txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for n in ('ring-closure-facets.tsv','ring-closure-sources.tsv','old-D2-extra-original-stock-facets.tsv'):
  pathlib.Path(n).write_bytes(z.extractfile('./'+n).read())
 print('MINIMAL_RING_FINSET_PINNED_CLOSURE_SOURCE_EXACT',r['facets'],r['source_files'],H(q))

r=p['Scope4_exact_original_provider'];txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 raw=z.extractfile('./'+r['raw_file']).read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(r['raw_file']).write_bytes(raw)
 log=z.extractfile('./actual-scope-full-CI-and-grouped6-local-transitive-graph-metadata-only.log').read()
 assert b'EXACT_ORIGINAL_ALTERNATE_SCOPE_FULL_CI_MATCH' in log and b'EXACT_ORIGINAL_GROUPED6_METADATA_LOCAL_TRANSITIVE_COMPLETE target=6 visited=51' in log
 assert sum(l.startswith(b'REQUIRED_RAW_DECL ') for l in log.splitlines())==6
 pathlib.Path('Scope4_exact_original_graph_metadata.log').write_bytes(log)
 print('SCOPE4_EXACT_UNIQUE_RAW_PROVIDER_METADATA_RESTORE_ONLY',r['raw_file'],len(raw),H(raw))

r=p['D3A_actual_original_selected6_load_only'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 accept=z.extractfile(n+'.acceptance.log').read()
 assert b'only_original_six_no_unused_raw_decl; strict_generator; doCheck=true; exact_types; std3; independent_K; no_cut' in accept
 raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(n+'.olean').write_bytes(raw)
 for f in (n+'.SHA256SUMS',n+'.acceptance.log','audit-presentation-only-preflight.json','observed-ring-import-only.json'):pathlib.Path(f).write_bytes(z.extractfile(f).read())
 pathlib.Path('D3A-actual-original-selected6-load-only.log').write_text('accepted original6 restore-only '+n+' '+H(raw)+'\n')
 print('ACTUAL_D3A_ORIGINAL_6_RESTORE_ONLY',n,len(raw),H(raw))
r=p['D3A_split_new_source_only'];txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for m in r['modules']:
  n=m['module'];src=z.extractfile('./'+n+'.lean').read();audit=z.extractfile('./Audit'+n+'.lean').read()
  assert H(src)==m['source_sha'] and H(audit)==m['audit_sha']
  pathlib.Path(n+'.lean').write_bytes(src);pathlib.Path('Audit'+n+'.lean').write_bytes(audit)
 pathlib.Path('exact-split-original-declaration-source-pins.json').write_bytes(z.extractfile('./exact-split-original-declaration-source-pins.json').read())
 print('EXACT_D3A_SPLIT_NEW_SOURCE_ORDINARY',len(r['modules']),sum(len(m['names'])for m in r['modules']),H(q))

r=p['D3A_actual_93_four_load_only'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 accept=z.extractfile(n+'.acceptance.log').read();assert b'exact_named_types=4; std3; independent_K; no_cut' in accept
 raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256'];pathlib.Path(n+'.olean').write_bytes(raw)
 pathlib.Path(n+'.SHA256SUMS').write_bytes(z.extractfile(n+'.SHA256SUMS').read());pathlib.Path(n+'.acceptance.log').write_bytes(accept)
 pathlib.Path('D3A-actual-93-four-load-only.log').write_text('accepted original 93 four restore-only '+n+' '+H(raw)+'\n')
 print('ACTUAL_D3A_ORIGINAL_93_FOUR_RESTORE_ONLY',n,len(raw),H(raw))
r=p['D3AsplitR2_observed_two_unit_repairs'];txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 assert json.loads(z.extractfile('./exact-observed-proofonly-W-and-Fubini-iftrue-repairs.json').read())==r['exact_two_repairs']
 for e in r['exact_two_repairs']:
  f=pathlib.Path(e['name']);old=f.read_bytes()
  assert H(old)==e['old_sha'];a=e['old'].encode();b=e['new'].encode();assert old.count(a)==1
  new=old.replace(a,b,1);assert new.replace(b,a,1)==old and H(new)==e['new_sha'] and new==z.extractfile('./'+e['name']).read()
  f.write_bytes(new)
 pathlib.Path('D3AsplitR2-observed-two-unit-repairs.json').write_bytes(z.extractfile('./exact-observed-proofonly-W-and-Fubini-iftrue-repairs.json').read())
 pathlib.Path('D3AsplitR2-executable-source-unchanged-audit.json').write_bytes(z.extractfile('./binary-executable-body-unchanged-source-audit.json').read())
 print('EXACT_D3ASPLITR2_OBSERVED_ONLY_TWO_UNIT_SOURCE_REPAIRS',len(r['exact_two_repairs']))

actual=[]
for r in [p['LiteralBody_actual_load_only'],p['four_core_actual_load_only']]:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  accept=z.extractfile(n+'.acceptance.log').read();assert ('exact_named_types='+str(r.get('types',1))+'; std3; independent_K; no_cut').encode() in accept
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  if 'source_sha256' in r:
   assert H(pathlib.Path(n+'.lean').read_bytes())==r['source_sha256']==H(z.extractfile(n+'.lean').read())
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
  pathlib.Path(n+'.SHA256SUMS').write_bytes(z.extractfile(n+'.SHA256SUMS').read());pathlib.Path(n+'.acceptance.log').write_bytes(accept)
  actual.append((n,len(raw),H(raw)));print('ACTUAL_LITERAL_AND_OLD_FOUR_CORE_RESTORE_ONLY',*actual[-1])
pathlib.Path('actual-literal-and-four-core-load-only.json').write_text(json.dumps(actual,indent=2)+'\n')
r=p['independent_normalform_exec_hall_source'];txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for m in r['modules']:
  n=m['module'];src=z.extractfile('./'+n+'.lean').read();au=z.extractfile('./Audit'+n+'.lean').read()
  assert H(src)==m['source_sha'] and H(au)==m['audit_sha']
  pathlib.Path(n+'.lean').write_bytes(src);pathlib.Path('Audit'+n+'.lean').write_bytes(au)
 for n,h in r['finpi']['files'].items():
  f=z.extractfile('./'+n).read();assert H(f)==h;pathlib.Path(n).write_bytes(f)
 print('EXACT_INDEPENDENT_132_SOURCE',len(r['modules']),sum(len(m['names']) for m in r['modules']),H(q))


for r in p['D4R2_only_observed_range_and_Hall_args']:
 f=pathlib.Path(r['name']);old=f.read_bytes();assert H(old)==r['old_sha'];new=old
 for e in r['pairs']:
  a=e['old'].encode();b=e['new'].encode();assert new.count(a)==1;new=new.replace(a,b,1)
 inv=new
 for e in reversed(r['pairs']):
  a=e['old'].encode();b=e['new'].encode();assert inv.count(b)==1;inv=inv.replace(b,a,1)
 assert inv==old and H(new)==r['new_sha'];f.write_bytes(new)
pathlib.Path('D4R2-exact-observed-range-and-Hall-arguments-audit.json').write_text(json.dumps(p['D4R2_only_observed_range_and_Hall_args'],indent=2)+'\n')
print('EXACT_D4R2_OBSERVED_TWO_FIN_RANGE_ETA_AND_THREE_HALL_PROOF_REPAIRS')

r=p['old_actual_pure8_restore_only'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 accept=z.extractfile('acceptance.log').read();assert b'ACTUAL_CANONICAL_ROSTER_SCALAR_ALGEBRA_8_EXACT_TYPES_STD3_INDEPENDENT_K' in accept
 rt=json.loads(z.extractfile('ACTUAL-8-RECEIPT.json').read());assert rt['strict_named_types']==8 and rt['independent_K'] is True and rt['object_sha256']==r['raw_sha256']
 n=r['module'];raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 pathlib.Path('pure8-old-actual-load-only.json').write_text(json.dumps(rt,indent=2)+'\n')
 print('EXACT_OLDER_PURE8_OBJECT_LOAD_ONLY',n,len(raw),H(raw))
actual=[]
for r in p['D4R2_normal_Hall3_and_signed_total_dependencies_load_only']:
 txt=get(r.get('commit',os.environ['CAPSULE_COMMIT']),r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  accept=z.extractfile(n+'.acceptance.log').read();assert ('exact_named_types='+str(r['types'])+'; std3; independent_K; no_cut').encode() in accept
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  assert H(z.extractfile(n+'.lean').read())==r['source_sha']
  if r['types'] in [6,3]:assert H(pathlib.Path(n+'.lean').read_bytes())==r['source_sha']
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
  actual.append((n,len(raw),H(raw)));print('EXACT_D4R2_AND_SIGNED_TOTAL_PARENTS_LOADONLY',*actual[-1])
pathlib.Path('D4R2-and-signed-total-four-actual-parents-load-only.json').write_text(json.dumps(actual,indent=2)+'\n')

actual=[]
for r in p['D5_actual_pure_cyclic_M_and_max4_load_only']:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
  accept=z.extractfile('./ACTUAL-ACCEPTANCE.txt').read();assert b'actual' in accept.lower() and b'independent K' in accept and b'accepted '+str(r['types']).encode()+b' declaration' in accept
  n=r['module'];raw=z.extractfile('./'+n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
  actual.append((n,len(raw),H(raw)));print('EXACT_D5_PURE_CYCLIC_M_MAX_LOADONLY',*actual[-1])
for r in p['D5_actual_original_FA113_cap_dependencies_load_only']:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  accept=z.extractfile(n+'.acceptance.log').read();assert ('exact_named_types='+str(r['types'])+'; std3; independent_K; no_cut').encode() in accept
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
  actual.append((n,len(raw),H(raw)));print('EXACT_D5_ORIGINAL_FA113_CAP_DEPENDENCY_LOADONLY',*actual[-1])
pathlib.Path('D5-actual-cyclic-pure-and-FA113-cap-six-parents-load-only.json').write_text(json.dumps(actual,indent=2)+'\n')
for r in p['D5_actual_original_native_cyclic_sources']:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  rows=z.extractfile('./SHA256SUMS').read().decode().splitlines();assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
  n=r['module'];src=z.extractfile('./'+n+'.lean').read();aud=z.extractfile('./Audit'+n+'.lean').read();assert H(src)==r['source_sha'] and H(aud)==r['audit_sha']
  pathlib.Path(n+'.lean').write_bytes(src);pathlib.Path('Audit'+n+'.lean').write_bytes(aud)
  print('EXACT_D5_ORIGINAL_NEW_NATIVE_SOURCE',n,H(src),len(r['names']))
r=p['D5_exact_FA113_M10_final_consumer_source'];n=r['module'];src=r['source'].encode();aud=r['audit'].encode();assert H(src)==r['source_sha'] and H(aud)==r['audit_sha']
pathlib.Path(n+'.lean').write_bytes(src);pathlib.Path('Audit'+n+'.lean').write_bytes(aud)
print('EXACT_D5_FA113_EXPLICIT_ALL_M10_LIST_CERTIFICATE_CONSUMER_SOURCE',n,H(src))

# Observed D5 strict only goal repair, after exact original source restore.
n='ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29'
p0=pathlib.Path(n+'.lean')
q0=p0.read_bytes()
old0=b'        have rot:finRotate (a+1) (0:Fin (a+1))=0:=by rw [last,finRotate_last]\n'
new0=b'        have rot:finRotate (a+1) (0:Fin (a+1))=0:=by rw [last,finRotate_last]; exact last\n'
assert H(q0)=='fe877235e9e9f60aca80d4b19f53bb50087790d5d5cdce64574fe6c3a04f2cd6' and q0.count(old0)==1 and q0.splitlines()[88]==old0[:-1]
q1=q0.replace(old0,new0,1)
assert H(q1)=='0eb47860fbfbb8d45c2fd167f0e62369a2bcb563284ed993af2ca6a6db79e866' and q1.replace(new0,old0,1)==q0
assert H(pathlib.Path('Audit'+n+'.lean').read_bytes())=='ab8142043991b42a462186389f8e5f44050093521c4bb1a56acfd726437d82c3'
p0.write_bytes(q1)
pathlib.Path('D5R2-observed-exact-one-line-original-repair.json').write_text(json.dumps({'module': 'ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29', 'old_sha': 'fe877235e9e9f60aca80d4b19f53bb50087790d5d5cdce64574fe6c3a04f2cd6', 'new_sha': '0eb47860fbfbb8d45c2fd167f0e62369a2bcb563284ed993af2ca6a6db79e866', 'unchanged_audit_sha': 'ab8142043991b42a462186389f8e5f44050093521c4bb1a56acfd726437d82c3', 'exact_old_line': '        have rot:finRotate (a+1) (0:Fin (a+1))=0:=by rw [last,finRotate_last]\n', 'exact_new_line': '        have rot:finRotate (a+1) (0:Fin (a+1))=0:=by rw [last,finRotate_last]; exact last\n', 'line': 89, 'original_actual_job': 162378728283, 'old_actual_accepted': 0, 'reason': 'Observed remaining goal equals existing last; original types and assumptions unchanged. No proof replay.'},indent=2)+'\n')
print('EXACT_D5R2_OBSERVED_ZERO_AXIS_LAST_ONE_LINE_ONLY',n,H(q0),H(q1))


# D5R2 current actual cyclic5 old proof restored as a raw object, never replay.
r={'module': 'ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162383298036-H3-W193-D5R2-ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'blob': 'b7cd15d840fe5e23559f2b10f37ea56ba98c58a7', 'bytes': 131808, 'sha256': 'd8beb70c1fa7f4540808ef2022b2f3b28a7327e1c26d4d6ea33e9bc3a33066c5', 'members': 44, 'named_types': 5, 'raw_bytes': 351168, 'raw_sha256': '48d6d70f2aaaea5b105025bad769a70ca0d05e8c8c101e9f9cde0ea01e50a181'}
txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 m=r['module'];rows=z.extractfile(m+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 assert b'exact_named_types=5; std3; independent_K; no_cut' in z.extractfile(m+'.acceptance.log').read()
 raw=z.extractfile(m+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(m+'.olean').write_bytes(raw);pathlib.Path(m+'.restored-K-accepted').write_text(H(raw)+'\n')
pathlib.Path('D5R2-original-cyclic5-actual-load-only.json').write_text(json.dumps(r,indent=2)+'\n')
print('EXACT_D5R2_ORIGINAL_CYCLIC5_ACTUAL_LOAD_ONLY',m,H(raw))
# D5R2 rotation3 strict linter observed one proof-local exact line only.
n='ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29'
p0=pathlib.Path(n+'.lean');q0=p0.read_bytes()
old0=b'  letI : NeZero a:=\xe2\x9f\xa8Nat.ne_of_gt ap\xe2\x9f\xa9\n'
new0=b'  let : NeZero a:=\xe2\x9f\xa8Nat.ne_of_gt ap\xe2\x9f\xa9\n'
assert H(q0)=='fda735908bb796bd35cfafc8d39ee02d024beef201d0afbc9d11d120be9e800f' and q0.count(old0)==1 and q0.splitlines()[119]==old0[:-1]
q1=q0.replace(old0,new0,1)
assert H(q1)=='4d4b91b3a2436f87cde1e1eef24f5a0426a950b7d96191c02846638759390a94' and q1.replace(new0,old0,1)==q0
assert H(pathlib.Path('Audit'+n+'.lean').read_bytes())=='453685566b603425d6b25ca2710ca3cf88525d969cdef4521dbc58bcf4c68a6d'
p0.write_bytes(q1)
pathlib.Path('D5R3-observed-original-proof-local-let-only.json').write_text(json.dumps({'module': 'ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29', 'old_sha': 'fda735908bb796bd35cfafc8d39ee02d024beef201d0afbc9d11d120be9e800f', 'new_sha': '4d4b91b3a2436f87cde1e1eef24f5a0426a950b7d96191c02846638759390a94', 'unchanged_audit_sha': '453685566b603425d6b25ca2710ca3cf88525d969cdef4521dbc58bcf4c68a6d', 'exact_old_line': '  letI : NeZero a:=⟨Nat.ne_of_gt ap⟩\n', 'exact_new_line': '  let : NeZero a:=⟨Nat.ne_of_gt ap⟩\n', 'line': 120, 'original_actual_job': 162383298036, 'reason': 'Observed proof irrelevance linter prefers let. This one proof-local binder changes; theorem/assumptions/imports unchanged.'},indent=2)+'\n')
print('EXACT_D5R3_ORIGINAL_ROTATION_ONE_LINE_ONLY',n,H(q0),H(q1))


# D5R3 actual rotation3 and final conditional M10 consumer1 restore only.
for r in [{'module': 'ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 121324, 'sha256': '4bb5385912a2430dc3ca507fcf045683ac13b7877b363869c7e6b9c39f51c884', 'blob': '36ffa8c6f7f4a0eef60b962b7a9aedaec5056c66', 'members': 46, 'named_types': 3, 'raw_bytes': 306688, 'raw_sha256': '5846a657dcea1c3a533f3e1fa15903e8f2b4d66d0adee55cc2572fcb004edcaf'}, {'module': 'ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 62332, 'sha256': 'c4b043215e628eb795fb88b1155574f0f35667f948a6ff0e87216d7056112ad1', 'blob': '0f0bc4fe05b32fb2c458567acde351a422c9446c', 'members': 46, 'named_types': 1, 'raw_bytes': 88696, 'raw_sha256': 'ddcbf831068ac5107c900edd3bdfac5c81a39e100a7b38016a60b536231157d3'}]:
 txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  assert ('exact_named_types='+str(r['named_types'])+'; std3; independent_K; no_cut').encode()in z.extractfile(n+'.acceptance.log').read()
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 print('EXACT_D5R3_ORIGINAL_ROTATION_AND_M10_ACTUAL_LOAD_ONLY',n,H(raw))
r={'module': 'H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Streaming-M-20261229-H3-W193-132-Actual-Exact-Streaming-Tails-And-MaxFirst-All-Original-List-Certificates-Pure2-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt', 'bytes': 64716, 'sha256': 'd175f822a2c5eb94a4b7e80a45cf7c976bdbf8c47118cf6b4022fe8753a67248', 'blob': '19e087c3393e343485fa6db94f44b57923283241', 'members': 14, 'named_types': 2, 'raw_bytes': 251464, 'raw_sha256': '9fa2b9910b18a9e002274625225debe21989e0c0307786f5faec89a21f85a0dd', 'existing_exact_parents': {'H3ExactFiniteCyclicOwnerMarkEnumerationDec29': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a'}}
txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 accept=z.extractfile('ACTUAL-ACCEPTANCE.txt').read();assert b'independent K' in accept and b'new exact2 pure streaming equivalence' in accept
 for n,h in r['existing_exact_parents'].items():
  assert H(pathlib.Path(n+'.olean').read_bytes())==h
 n=r['module'];raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
print('EXACT_D7_PURE2_STREAMING_LOAD_ONLY',n,H(raw))
u={'module': 'ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29', 'source': '-- SOURCE ONLY. Direct exact all-list proof consumption without a large M list.\nimport H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29\nimport ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29\nset_option autoImplicit false\nopen H3ExactFiniteCyclicOwnerMarkEnumerationDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29\nnamespace RectangularH3.Backwards107\n\n/-- Proof-carrying streaming coverage. The test must soundly disprove ALL\noriginal A for every generated original M it claims is rejected. Passing\nthe streaming verifier covers exactly the maximal-first original M≤10\nlist domain. No sampled rejection or external solver assertion suffices. -/\ntheorem actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29\n    (test:List Nat→Bool)\n    (sound:∀xs∈maxFirstClosedMarkLists 13 48 10 113 13,test xs=true→\n      ∀A:Fin 13→Fin 13→Nat,¬ExactOriginalThirdGroupedBody 13 48 113\n        (originalMFromMarkList xs) (originalDFromMarkList 13 xs) A)\n    (all:streamingMaxFirstAll 13 48 10 113 test 13=true):\n    ¬thirdExactGroupedHit0031 13 13 48 := by\n  apply actual_FA113_original_gate132_nonhit_of_every_exact_max_first_M10_list_certificate_dec29\n  intro xs hx\n  exact sound xs hx ((exact_streaming_max_first_all_iff_every_original_list_certificate_dec29\n    13 48 10 113 test 13).mp all xs hx)\nend RectangularH3.Backwards107\n', 'audit': 'import ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107\n#check @actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29\n#print axioms actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29\n', 'source_sha': 'da2787782f6cea91c7a6c59a49a9853e0e65965d8a638e35939c6c58a7eef5b9', 'audit_sha': '7e8f816451b724acb5dd070b6ddf8df5f271d34803290fb9091dc221758563b1', 'names': ['RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29']}
n=u['module'];s=u['source'].encode();a=u['audit'].encode()
assert H(s)==u['source_sha'] and H(a)==u['audit_sha']
pathlib.Path(n+'.lean').write_bytes(s);pathlib.Path('Audit'+n+'.lean').write_bytes(a)
pathlib.Path('D7-exact-streaming-M10-proof-only-pins.json').write_text(json.dumps({'actual_D5R3': [{'module': 'ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 121324, 'sha256': '4bb5385912a2430dc3ca507fcf045683ac13b7877b363869c7e6b9c39f51c884', 'blob': '36ffa8c6f7f4a0eef60b962b7a9aedaec5056c66', 'members': 46, 'named_types': 3, 'raw_bytes': 306688, 'raw_sha256': '5846a657dcea1c3a533f3e1fa15903e8f2b4d66d0adee55cc2572fcb004edcaf'}, {'module': 'ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 62332, 'sha256': 'c4b043215e628eb795fb88b1155574f0f35667f948a6ff0e87216d7056112ad1', 'blob': '0f0bc4fe05b32fb2c458567acde351a422c9446c', 'members': 46, 'named_types': 1, 'raw_bytes': 88696, 'raw_sha256': 'ddcbf831068ac5107c900edd3bdfac5c81a39e100a7b38016a60b536231157d3'}], 'pure_streaming2': {'module': 'H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Streaming-M-20261229-H3-W193-132-Actual-Exact-Streaming-Tails-And-MaxFirst-All-Original-List-Certificates-Pure2-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt', 'bytes': 64716, 'sha256': 'd175f822a2c5eb94a4b7e80a45cf7c976bdbf8c47118cf6b4022fe8753a67248', 'blob': '19e087c3393e343485fa6db94f44b57923283241', 'members': 14, 'named_types': 2, 'raw_bytes': 251464, 'raw_sha256': '9fa2b9910b18a9e002274625225debe21989e0c0307786f5faec89a21f85a0dd', 'existing_exact_parents': {'H3ExactFiniteCyclicOwnerMarkEnumerationDec29': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a'}}, 'source': {'module': 'ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29', 'source_sha': 'da2787782f6cea91c7a6c59a49a9853e0e65965d8a638e35939c6c58a7eef5b9', 'audit_sha': '7e8f816451b724acb5dd070b6ddf8df5f271d34803290fb9091dc221758563b1', 'names': ['RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29']}},indent=2)+'\n')

PIN_LOAD

mkdir source
tar -xJf exact-W193-source.tar.xz -C source
(cd source && sha256sum -c SHA256SUMS)
mkdir slack-source
tar -xJf exact-W193-slack-source.tar.xz -C slack-source
(cd slack-source && sha256sum -c SHA256SUMS)
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.NormNum Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Fintype.Pi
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




python3 - <<'EXTRA_STOCK'
import hashlib,json,os,pathlib
p=json.load(open('requested-source-pins.json'))['new_stock_direct_pins']
for n,h in p['source'].items():
 assert hashlib.sha256((pathlib.Path('mathlib')/n).read_bytes()).hexdigest()==h,n
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')]
for e in p['facets']:
 n=e['module_facet'];q=next((p/n for p in paths if (p/n).is_file()),None)
 assert q and q.stat().st_size==e['bytes'] and hashlib.file_digest(q.open('rb'),'sha256').hexdigest()==e['sha256'],n
old={l.split('\t')[2] for l in pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines()};extra={}
for q in paths:
 if not q.is_dir() or q==pathlib.Path(os.getcwd()) or 'lean-4.33.1-linux/lib/lean' in str(q):continue
 for f in q.rglob('*.olean*'):
  if not f.is_file() or f.name.endswith('.hash'):continue
  n=str(f.relative_to(q))
  if n not in old and n not in extra:extra[n]=(hashlib.file_digest(f.open('rb'),'sha256').hexdigest(),f.stat().st_size)
pathlib.Path('extra-grouped-stock-facets.tsv').write_text(''.join(h+'\t'+str(b)+'\t'+n+'\n' for n,(h,b) in sorted(extra.items())))
print('exact original already verified direct stock facets',len(p['facets']),'all extra actual facet hashes',len(extra))
EXTRA_STOCK

python3 - <<'RING_STOCK_CLOSURE' |tee minimal-ring-import-closure-check.log
import hashlib,json,os,pathlib
p=json.load(open('requested-source-pins.json'))['minimal_mul_sum_fixed_stock_closure']
H=lambda f:hashlib.file_digest(f.open('rb'),'sha256').hexdigest()
sources=pathlib.Path('ring-closure-sources.tsv').read_text().splitlines();assert len(sources)==p['source_files']
for l in sources:
 h,size,n=l.split('\t');f=pathlib.Path('mathlib')/n;assert f.is_file() and f.stat().st_size==int(size) and H(f)==h,n
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')]
for filename,expected in [('ring-closure-facets.tsv',p['facets']),('old-D2-extra-original-stock-facets.tsv',121)]:
 rows=pathlib.Path(filename).read_text().splitlines();assert len(rows)==expected
 for l in rows:
  h,size,n=l.split('\t');f=next((x/n for x in paths if (x/n).is_file()),None)
  assert f and f.stat().st_size==int(size) and H(f)==h,n
 print('EXACT_PINNED_STOCK_CLOSURE',filename,len(rows),H(pathlib.Path(filename)))
print('EXACT_MINIMAL_RING_FINSET_SOURCE_PIN',len(sources),H(pathlib.Path('ring-closure-sources.tsv')))
RING_STOCK_CLOSURE

python3 - <<'FIN_PI_CLOSURE' | tee minimal-fin-pi-closure-check.log
import hashlib,json,os,pathlib
p=json.load(open('requested-source-pins.json'))['independent_normalform_exec_hall_source']['finpi']
H=lambda f:hashlib.file_digest(f.open('rb'),'sha256').hexdigest()
for n,h in p['files'].items():assert H(pathlib.Path(n))==h,n
rows=pathlib.Path('fin-pi-closure-sources.tsv').read_text().splitlines();assert len(rows)==p['source_files']
for l in rows:
 h,size,n=l.split('\t');f=pathlib.Path('mathlib')/n;assert f.is_file() and f.stat().st_size==int(size) and H(f)==h,n
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')]
for filename,expected in [('fin-pi-closure-facets.tsv',p['facets']),('fin-pi-only-new-facets.tsv',p['new_facets'])]:
 rows=pathlib.Path(filename).read_text().splitlines();assert len(rows)==expected
 for l in rows:
  h,size,n=l.split('\t');f=next((q/n for q in paths if (q/n).is_file()),None)
  assert f and f.stat().st_size==int(size) and H(f)==h,n
 print('EXACT_PINNED_FIN_PI_CLOSURE',filename,len(rows),H(pathlib.Path(filename)))
FIN_PI_CLOSURE

S=SelectedExactOriginalGroupedBudgetAndThirdGroupedDec29
test -s "$S.olean"
test -s D3A-actual-original-selected6-load-only.log
cat D3A-actual-original-selected6-load-only.log
run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then cat "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then cat "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then cat "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log source/exact-original-93-132-four-definitions.log source/exact-original-GroupedBudget0411.log "$S.SHA256SUMS" "$S.acceptance.log" mathlib-raw-facet-check.log extra-grouped-stock-facets.tsv audit-presentation-only-preflight.json minimal-ring-import-closure-check.log observed-ring-import-only.json Scope4_exact_original_graph_metadata.log D3A-actual-original-selected6-load-only.log exact-split-original-declaration-source-pins.json split-stage-parent-load-only.log D3A-actual-93-four-load-only.log ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29.SHA256SUMS ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29.acceptance.log D3AsplitR2-observed-two-unit-repairs.json D3AsplitR2-executable-source-unchanged-audit.json actual-literal-and-four-core-load-only.json source-split-exact-import-only-original-sha.json minimal-fin-pi-closure-check.log fin-pi-static-closure.log D4R2-exact-observed-range-and-Hall-arguments-audit.json pure8-old-actual-load-only.json D4R2-and-signed-total-four-actual-parents-load-only.json D5-actual-cyclic-pure-and-FA113-cap-six-parents-load-only.json D5R2-observed-exact-one-line-original-repair.json D5R2-original-cyclic5-actual-load-only.json D5R3-observed-original-proof-local-let-only.json D7-exact-streaming-M10-proof-only-pins.json)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}


run_checked () {
 local T="$1" A="$2" deps="$3"; shift 3
 printf 'actual selected6 raw load-only %s\n' "$(sha256sum "$S.olean")" > split-stage-parent-load-only.log
 for m in $deps;do
   if ! test -e "$m.actual-K-accepted" && ! test -e "$m.restored-K-accepted";then
     printf 'SKIPPED_NEW_STAGE_UNACCEPTED_DEPENDENCY %s %s\n' "$T" "$m";return 0
   fi
   test -f "$m.olean"
   sha256sum "$m.olean" >> split-stage-parent-load-only.log
 done
 run_stage "$T" "$A" "$@" || true
}
# D5R2 actual five cyclic declarations restore only; no new run here.
run_checked ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29 H3-W193-D7-ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29-Strict-Type-IndK-Dec29.tar.xz 'H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29 ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29' RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29
printf 'EXACT_W193_D7_STREAMING_M10_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
