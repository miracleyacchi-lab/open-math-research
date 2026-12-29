#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-w193-d9-streaming-exact-direct'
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
  ]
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
 # This marker is emitted ONLY after genuine actual prior receipt and exact raw match.
 assert n=='ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29' and H(raw)=='31c82a217bab9898cc9a921aed1b140fb7a83db470acebe7b88bc1a1cd46ba6c' and len(rows)==30
 expected93={'strict.metrics': '7240d707836e6bb3f75a8bd12d9fef097583ac90f737b168518b9a66d1749f7e', 'type.metrics': '48d720943b758133844603001d8c62e82ce05b0c7ff998d6dde2160047b3323d', 'kernel.metrics': 'db27d347ac1a6d9ecbe97f58b8abd22717eefbb0147561341449901e1166dcae', 'kernel.log': 'abc31bcb8209887475f28971f6d65c22ed93302de838be443b1b0377e142d30e', 'type-axioms.json': 'a57c86bae56cc2cde706acc870ccb63356ffe77a9b5b27173ebc0d4a55c6e21a', 'acceptance.log': '43ac8e04e81a1c8d58f0b00be60ae254a661785fb3c9ae47c9d6590635e7fdf7', 'SHA256SUMS': 'd0c37654ab21d25d972a264fed072e36596b94fcb32d68f46dcda349bbc88def'}
 assert all(H(z.extractfile(n+'.'+f).read())==h for f,h in expected93.items())
 for f in ('strict.metrics','type.metrics','kernel.metrics'):assert b'exit=0' in z.extractfile(n+'.'+f).read()
 assert ('replaying '+n).encode() in z.extractfile(n+'.kernel.log').read()
 typ=json.loads(z.extractfile(n+'.type-axioms.json').read());assert len(typ['verified_named_std3'])==4
 assert all(not set(ax.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}for _,ax in typ['verified_named_std3'])
 pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 pathlib.Path('D6R2-exact-genuine-prior93-restored-marker.json').write_text(json.dumps(dict(raw=H(raw),actual_named_types=4,metric_file_shas=expected93),indent=2)+'\n')
 print('EXACT_D6R2_GENUINE_93_ACTUAL_MARKER',n,H(raw))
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


# Restore only actual original Hall4 tail, the previously accepted Hall1 receipt.
r={'module': 'ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162375594043-H3-W193-D4R3-Independent-ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'blob': '0c8c81a56c6ded60c697ee62775c5c27078e597e', 'bytes': 72556, 'sha256': 'fb479bc66a1e6fda03398a24f28d149250724338bd9a819c13d356ee3ad001f6', 'members': 42, 'raw_bytes': 139024, 'raw_sha256': '2161dd489dc21e3580ebc7c28c38593826873b9d1bdc2f7f2e31f645cfb2fa82'}
txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n=r['module'];rws=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rws)==r['members'] and all(H(z.extractfile(f).read())==v for v,f in [row.split('  ',1)for row in rws])
 assert b'exact_named_types=1; std3; independent_K; no_cut' in z.extractfile(n+'.acceptance.log').read()
 raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
print('EXACT_D6_HALL_LAST1_ACTUAL_LOAD_ONLY',n,H(raw))
pathlib.Path('D6-Hall-last1-original-actual-load-only.json').write_text(json.dumps(r,indent=2)+'\n')
for u in [{'module': 'ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29', 'source': '-- SOURCE ONLY. Original local group-budget projection (necessary only).\nimport ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n\ndef originalGroupStock {a n:Nat} (M:Fin a→Nat) (d:Fin a→Fin n) (j:Fin n):Nat :=\n  ∑i:Fin a,if d i=j then M i else 0\n\n/-- An exact original quota cannot exceed all its own original group stock.\nNo owner split or relabelling is asserted by this necessary bound. -/\ntheorem original_quota_le_actual_same_group_stock_dec29\n    {a n:Nat} (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (row:∀ i,(∑g:Fin a,A i g)=M i) (j:Fin n) (g:Fin a):\n    RectangularH3.Backwards107.groupedQuota0411 d A j g≤originalGroupStock M d j := by\n  unfold RectangularH3.Backwards107.groupedQuota0411 originalGroupStock\n  apply Finset.sum_le_sum\n  intro i _\n  by_cases h:d i=j\n  · rw [if_pos h,if_pos h]\n    rw [←row i]\n    exact Finset.single_le_sum (f:=fun z:Fin a=>A i z) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)\n  · rw [if_neg h,if_neg h]\n\n/-- Original positive group quota contains a positive sender term, each\nof which has the same original chunk lower d(i)+1. -/\ntheorem original_quota_positive_chunk_minimum_dec29\n    {a n:Nat} (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (chunk:∀ i g,A i g=0∨(d i).val+1≤A i g) (j:Fin n) (g:Fin a):\n    RectangularH3.Backwards107.groupedQuota0411 d A j g=0 ∨\n      j.val+1≤RectangularH3.Backwards107.groupedQuota0411 d A j g := by\n  let Q:=RectangularH3.Backwards107.groupedQuota0411 d A j g\n  change Q=0∨j.val+1≤Q\n  by_cases h:j.val+1≤Q\n  · exact Or.inr h\n  · left\n    unfold Q RectangularH3.Backwards107.groupedQuota0411\n    apply Finset.sum_eq_zero\n    intro i _\n    by_cases e:d i=j\n    · rw [if_pos e]\n      rcases chunk i g with zero|lower\n      · exact zero\n      · have one:A i g≤Q:=by\n          unfold Q RectangularH3.Backwards107.groupedQuota0411\n          have hh:=Finset.single_le_sum\n            (f:=fun z:Fin a=>if d z=j then A z g else 0)\n            (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)\n          rw [if_pos e] at hh\n          exact hh\n        rw [e] at lower\n        omega\n    · rw [if_neg e]\n\n\n#print axioms original_quota_le_actual_same_group_stock_dec29\n#print axioms original_quota_positive_chunk_minimum_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n', 'audit': 'import ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n#check @original_quota_le_actual_same_group_stock_dec29\n#print axioms original_quota_le_actual_same_group_stock_dec29\n#check @original_quota_positive_chunk_minimum_dec29\n#print axioms original_quota_positive_chunk_minimum_dec29\n', 'source_sha': '70c47ba1dc2cf5754783c4b48f2473dc43ffad125bc755ced4124150c0b4e0f2', 'audit_sha': '63771536b7d1c993b3fd6bd0c79e15791c27fa769aab5eb5636e4ba63ce69823', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_quota_le_actual_same_group_stock_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_quota_positive_chunk_minimum_dec29'], 'deps': ['ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29']}, {'module': 'ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29', 'source': '-- SOURCE ONLY. Original local group-budget projection (necessary only).\nimport ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n\ndef originalNegativeLowerMass {a:Nat} (b c r:Nat) (M:Fin a→Nat):Int :=\n  ∑g:Fin a,max (-originalGroupedL b c r M g) 0\n\ndef originalResidualNonnegativeExcess {a:Nat} (b c r:Nat) (M:Fin a→Nat):Int :=\n  originalGroupedSlack a b c r-originalNegativeLowerMass b c r M\n\n/-- All excess over positive demands is the exact rounding slack left\nafter the compulsory negative-lower deficits. No nonnegative lower\nsubstitution is made in the original equation, only this derived bound. -/\ntheorem original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (rank:2*b≤r) (h:ExactOriginalThirdGroupedBody b c r M d A):\n    (∑g:Fin a,(originalGroupedW d A g-max (originalGroupedL b c r M g) 0))=\n      originalResidualNonnegativeExcess b c r M := by\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨hR,row,_,_,bm,ct,_,weights,_,_,_⟩:=hh\n  have total:=actual_original_third_grouped_signed_excess_total_is_exact_rank_rounding_slack_dec29\n    b c r M d A rank hR row bm ct weights\n  calc\n    _ = ∑g:Fin a,(originalGroupedW d A g-originalGroupedL b c r M g-max (-originalGroupedL b c r M g) 0) := by\n      apply Finset.sum_congr rfl\n      intro g _\n      by_cases z:0≤originalGroupedL b c r M g\n      · rw [max_eq_left z,max_eq_right (by omega : -originalGroupedL b c r M g≤0),sub_zero]\n      · rw [max_eq_right (by omega : originalGroupedL b c r M g≤0),max_eq_left (by omega : 0≤-originalGroupedL b c r M g)]\n        omega\n    _ = (∑g:Fin a,(originalGroupedW d A g-originalGroupedL b c r M g))-\n          originalNegativeLowerMass b c r M :=\n      Finset.sum_sub_distrib (fun g:Fin a=>originalGroupedW d A g-originalGroupedL b c r M g)\n        (fun g=>max (-originalGroupedL b c r M g) 0)\n    _ = _ := by unfold originalResidualNonnegativeExcess; rw [total]\n\n/-- The same actual g quota vector has weighted cost inside the exact\nnonnegative demand interval, whose width is the remaining global slack. -/\ntheorem original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (rank:2*b≤r) (h:ExactOriginalThirdGroupedBody b c r M d A) (g:Fin a):\n      max (originalGroupedL b c r M g) 0≤originalGroupedW d A g ∧\n      originalGroupedW d A g≤max (originalGroupedL b c r M g) 0+\n        originalResidualNonnegativeExcess b c r M := by\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,_,_,_,_,_,_,_,_,_,hX⟩:=hh\n  have pos (u:Fin a):0≤originalGroupedW d A u:=by unfold originalGroupedW;exact Int.natCast_nonneg _\n  have demand (u:Fin a):max (originalGroupedL b c r M u) 0≤originalGroupedW d A u:=\n    max_le (hX u) (pos u)\n  have one:originalGroupedW d A g-max (originalGroupedL b c r M g) 0≤\n      ∑u:Fin a,(originalGroupedW d A u-max (originalGroupedL b c r M u) 0):=\n    Finset.single_le_sum (f:=fun u:Fin a=>originalGroupedW d A u-max (originalGroupedL b c r M u) 0)\n      (fun i _=>sub_nonneg.mpr (demand i)) (Finset.mem_univ g)\n  rw [original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29 b c r M d A rank h] at one\n  exact ⟨demand g,by omega⟩\n\n\n#print axioms original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29\n#print axioms original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n', 'audit': 'import ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n#check @original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29\n#print axioms original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29\n#check @original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29\n#print axioms original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29\n', 'source_sha': '715fa5e920ef0797adbf26bb323c23bf713d53acb19d0a1cc53d8a114d5a40d5', 'audit_sha': '08dac59052af2de851ea9bcf1d53487bde2a061b70371b8d22dee8ae1a5d4dba', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29']}, {'module': 'ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29', 'source': "-- SOURCE ONLY. Original local group-budget projection (necessary only).\nimport ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n\n/-- A finite receiver-local necessary data problem. The original witness\nprovides exactly its original Q vector, in its own labels. Sufficient for\na proof of global impossibility when a receiver has NO such local Q, but\npositive local Q's do NOT automatically assemble a global A. -/\ndef LocalOriginalQuotaNecessary {a n:Nat} (b c r:Nat) (M:Fin a→Nat)\n    (d:Fin a→Fin n) (g:Fin a) (Q:Fin n→Nat):Prop :=\n  (∀ j,Q j≤originalGroupStock M d j) ∧\n  (∀ j,Q j=0∨j.val+1≤Q j) ∧\n  (∑j:Fin n,(j.val+1)*((Q j+originalGroupedE c M g-1)/originalGroupedE c M g))≤originalGroupedK b M g ∧\n  max (originalGroupedL b c r M g) 0≤((∑j:Fin n,j.val*Q j:Nat):Int) ∧\n  ((∑j:Fin n,j.val*Q j:Nat):Int)≤max (originalGroupedL b c r M g) 0+\n    originalResidualNonnegativeExcess b c r M\n\ntheorem actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (rank:2*b≤r) (h:ExactOriginalThirdGroupedBody b c r M d A):\n    ∀ g,LocalOriginalQuotaNecessary b c r M d g\n      (fun j=>RectangularH3.Backwards107.groupedQuota0411 d A j g) := by\n  intro g\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,row,chunk,_,_,_,_,_,_,hK,_⟩:=hh\n  have hI:=original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29\n    b c r M d A rank h g\n  exact ⟨fun j=>original_quota_le_actual_same_group_stock_dec29 M d A row j g,\n    fun j=>original_quota_positive_chunk_minimum_dec29 d A chunk j g,\n    hK g,hI.1,hI.2⟩\n\n/-- If all original active group weights are at least m, every positive\noriginal Q has value j≥m. Unused labels remain zero. -/\ntheorem original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29\n    {a n:Nat} (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (m:Nat) (min:∀ i,m≤(d i).val) (j:Fin n) (g:Fin a)\n    (pos:0<RectangularH3.Backwards107.groupedQuota0411 d A j g):\n    m≤j.val := by\n  by_cases h:m≤j.val\n  · exact h\n  · have zero:RectangularH3.Backwards107.groupedQuota0411 d A j g=0:=by\n      unfold RectangularH3.Backwards107.groupedQuota0411\n      apply Finset.sum_eq_zero\n      intro i _\n      have no:d i≠j:=by\n        intro e\n        have hm:=min i;rw [e] at hm;omega\n      rw [if_neg no]\n    omega\n\n/-- With K<2(m+1), at most one positive original quota group can be\npresent in one exact receiver. Therefore any positive weighted\nreceiver amount W is a multiple of a single actual permitted d. -/\ntheorem original_grouped_small_receiver_budget_forces_single_group_congruence_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (h:ExactOriginalThirdGroupedBody b c r M d A) (m:Nat)\n    (min:∀ i,m≤(d i).val) (g:Fin a) (small:originalGroupedK b M g<2*(m+1))\n    (positive:0<originalGroupedW d A g):\n    ∃ j:Fin n,m≤j.val ∧ j.val+1≤originalGroupedK b M g ∧\n      (∀ k:Fin n,k≠j→RectangularH3.Backwards107.groupedQuota0411 d A k g=0) ∧\n      originalGroupedW d A g=((j.val*RectangularH3.Backwards107.groupedQuota0411 d A j g:Nat):Int) := by\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,_,_,_,_,ct,_,_,_,hK,_⟩:=hh\n  let Q:Fin n→Nat:=fun j=>RectangularH3.Backwards107.groupedQuota0411 d A j g\n  let e:=originalGroupedE c M g\n  let F:Fin n→Nat:=fun j=>(j.val+1)*((Q j+e-1)/e)\n  have epos:0<e:=by unfold e originalGroupedE;have c0:=ct g;omega\n  have lower (j:Fin n) (qp:0<Q j):j.val+1≤F j:=by\n    have ceilpos:1≤(Q j+e-1)/e:=(Nat.le_div_iff_mul_le epos).mpr (by rw [Nat.one_mul];omega)\n    have h0:=Nat.mul_le_mul_left (j.val+1) ceilpos\n    rw [Nat.mul_one] at h0\n    exact h0\n  have posExists:∃j,0<Q j:=by\n    by_cases yes:∃j,0<Q j\n    · exact yes\n    · have allzero (j:Fin n):Q j=0:=by\n        by_cases z:Q j=0\n        · exact z\n        · exact (yes ⟨j,by omega⟩).elim\n      have w0:originalGroupedW d A g=0:=by\n        unfold originalGroupedW\n        change ((∑j:Fin n,j.val*Q j:Nat):Int)=0\n        simp only [allzero,Nat.mul_zero,Finset.sum_const_zero,Nat.cast_zero]\n      omega\n  obtain ⟨j,jpos⟩:=posExists\n  have jmin:=original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29 d A m min j g jpos\n  have cap:=actual_original_third_grouped_positive_quota_implies_actual_receiver_weight_cap_dec29 b c M d A ct hK g j jpos\n  have other (k:Fin n) (neq:k≠j):Q k=0:=by\n    by_cases z:Q k=0\n    · exact z\n    · have kp:0<Q k:=by omega\n      have kmin:=original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29 d A m min k g kp\n      have pair:F j+F k≤∑l:Fin n,F l:=by\n        have hsub:({j,k}:Finset (Fin n))⊆Finset.univ:=Finset.subset_univ _\n        have ht:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _=>Nat.zero_le (F l))\n        simpa [Ne.symm neq] using ht\n      have total:(∑l:Fin n,F l)≤originalGroupedK b M g:=hK g\n      have jlo:=lower j jpos\n      have klo:=lower k kp\n      omega\n  refine ⟨j,jmin,cap,other,?_⟩\n  unfold originalGroupedW\n  change ((∑k:Fin n,k.val*Q k:Nat):Int)=((j.val*Q j:Nat):Int)\n  congr 1\n  apply Finset.sum_eq_single j\n  · intro k _ neq\n    rw [other k neq,Nat.mul_zero]\n  · intro notmem\n    exact (notmem (Finset.mem_univ j)).elim\n\n#print axioms actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n#print axioms original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29\n#print axioms original_grouped_small_receiver_budget_forces_single_group_congruence_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n", 'audit': 'import ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\n#check @actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n#print axioms actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n#check @original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29\n#print axioms original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29\n#check @original_grouped_small_receiver_budget_forces_single_group_congruence_dec29\n#print axioms original_grouped_small_receiver_budget_forces_single_group_congruence_dec29\n', 'source_sha': 'edf24f14c2926a8c76e6fff52c98aa2c3a775fe3d33076dc440043760fa12b56', 'audit_sha': '8abd5f69c4eb881b20ebcb12bc95a6c38730cbd89b67dd179952f74b33b12d59', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_grouped_small_receiver_budget_forces_single_group_congruence_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29']}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29', 'source': "-- SOURCE ONLY. Same original A, M, d; group capacity and original forbidden\n-- placements are necessary. Local feasibility alone is never global A.\nimport ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29\nimport ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalActiveToThirdExactGroupedDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n\n/-- Every original group's total quota equals its original sender stock,\nby exact row sum and same owner d-label Fubini. -/\ntheorem actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29\n    {a n:Nat} (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (row:∀ i,(∑g:Fin a,A i g)=M i) (j:Fin n):\n    (∑g:Fin a,RectangularH3.Backwards107.groupedQuota0411 d A j g)=originalGroupStock M d j := by\n  unfold RectangularH3.Backwards107.groupedQuota0411 originalGroupStock\n  rw [Finset.sum_comm]\n  apply Finset.sum_congr rfl\n  intro i _\n  by_cases eq:d i=j\n  · simp only [if_pos eq,row i]\n  · simp only [if_neg eq,Finset.sum_const_zero]\n\n/-- A proof-carrying bound on any locally feasible original quota.\nThis can be supplied by the exact future finite receiver DP, but mere\nnumerical maxima or sampled searches do not prove this universal input. -/\ndef ExactUniversalLocalQuotaCap {a n:Nat} (b c r:Nat) (M:Fin a→Nat)\n    (d:Fin a→Fin n) (cap:Fin n→Fin a→Nat):Prop :=\n  ∀ j g (Q:Fin n→Nat), LocalOriginalQuotaNecessary b c r M d g Q→Q j≤cap j g\n\n/-- Global group capacity: a single original A must simultaneously provide\nits group's entire original stock to all receivers. -/\ntheorem actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (rank:2*b≤r) (h:ExactOriginalThirdGroupedBody b c r M d A)\n    (cap:Fin n→Fin a→Nat) (complete:ExactUniversalLocalQuotaCap b c r M d cap):\n    ∀ j,originalGroupStock M d j≤∑g:Fin a,cap j g := by\n  intro j\n  have actual:=actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n    b c r M d A rank h\n  have hh:=h;unfold ExactOriginalThirdGroupedBody at hh\n  have eq:=actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29 M d A hh.2.1 j\n  rw [←eq]\n  exact Finset.sum_le_sum (fun g _=>complete j g _ (actual g))\n\n/-- The stronger individual-owner supply condition. At explicitly\nforbidden original receivers i and finRotate i the original A is zero,\nand at all other recipients its value is at most the same group cap.\nNo owner substitution or independent per-row assignment asserted. -/\ntheorem actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (rank:2*b≤r) (h:ExactOriginalThirdGroupedBody b c r M d A)\n    (cap:Fin n→Fin a→Nat) (complete:ExactUniversalLocalQuotaCap b c r M d cap):\n    ∀ i,M i≤∑g:Fin a,if i≠g ∧ finRotate a i≠g then cap (d i) g else 0 := by\n  intro i\n  have actual:=actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n    b c r M d A rank h\n  have hh:=h;unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,row,_,forbid,_,_,_,_,_,_,_⟩:=hh\n  rw [←row i]\n  apply Finset.sum_le_sum\n  intro g _\n  by_cases good:i≠g ∧ finRotate a i≠g\n  · rw [if_pos good]\n    exact (actual_original_owner_charge_le_its_same_grouped_quota_dec29 d A i g).trans\n      (complete (d i) g _ (actual g))\n  · rw [if_neg good]\n    by_cases z:A i g=0\n    · rw [z]\n    · exact (good (forbid i g (by omega))).elim\n\n\n#print axioms actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29\n#print axioms actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29\n#print axioms actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n", 'audit': 'import ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n#check @actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29\n#print axioms actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29\n#check @actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29\n#print axioms actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29\n#check @actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29\n#print axioms actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29\n', 'source_sha': '4234c2e780e4e3bf9e2809750085d19563b37ca30ac5ae40e176029995a29b28', 'audit_sha': '80c8fab8d848315517755b80419dca2f6e5e9c0f4a89a2bb682c3e1af947d246', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29', 'ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29']}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29', 'source': "-- SOURCE ONLY. Same original A, M, d; group capacity and original forbidden\n-- placements are necessary. Local feasibility alone is never global A.\nimport ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactWeightedHallDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalActiveToThirdExactGroupedDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n\n/-- If one heavy original group j already consumes j+1, and every\npositive group's degree is >=m, then no second positive group fits when\nK<(j+1)+(m+1), even if K>=2(m+1). Thus W is exactly j*Q_j. -/\ntheorem original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat)\n    (h:ExactOriginalThirdGroupedBody b c r M d A) (m:Nat) (min:∀ i,m≤(d i).val)\n    (g:Fin a) (j:Fin n)\n    (jpos:0<RectangularH3.Backwards107.groupedQuota0411 d A j g)\n    (small:originalGroupedK b M g<(j.val+1)+(m+1)):\n      originalGroupedW d A g=((j.val*RectangularH3.Backwards107.groupedQuota0411 d A j g:Nat):Int) := by\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,_,_,_,_,ct,_,_,_,hK,_⟩:=hh\n  let Q:Fin n→Nat:=fun k=>RectangularH3.Backwards107.groupedQuota0411 d A k g\n  let e:=originalGroupedE c M g\n  let F:Fin n→Nat:=fun k=>(k.val+1)*((Q k+e-1)/e)\n  have ep:0<e:=by unfold e originalGroupedE;have h0:=ct g;omega\n  have costLower (k:Fin n) (qp:0<Q k):k.val+1≤F k:=by\n    have ceilpos:1≤(Q k+e-1)/e:=(Nat.le_div_iff_mul_le ep).mpr (by rw [Nat.one_mul];omega)\n    have h0:=Nat.mul_le_mul_left (k.val+1) ceilpos\n    rw [Nat.mul_one] at h0\n    exact h0\n  have other (k:Fin n) (neq:k≠j):Q k=0:=by\n    by_cases z:Q k=0\n    · exact z\n    · have kp:0<Q k:=by omega\n      have kmin:=original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29 d A m min k g kp\n      have two:F j+F k≤∑u:Fin n,F u:=by\n        have hs:({j,k}:Finset (Fin n))⊆Finset.univ:=Finset.subset_univ _\n        have t:=Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _=>Nat.zero_le (F i))\n        simpa [Ne.symm neq] using t\n      have total:(∑u:Fin n,F u)≤originalGroupedK b M g:=hK g\n      have jl:=costLower j jpos\n      have kl:=costLower k kp\n      omega\n  unfold originalGroupedW\n  change ((∑k:Fin n,k.val*Q k:Nat):Int)=((j.val*Q j:Nat):Int)\n  congr 1\n  apply Finset.sum_eq_single j\n  · intro k _ neq\n    rw [other k neq,Nat.mul_zero]\n  · intro hmem\n    exact (hmem (Finset.mem_univ j)).elim\n\n/-- Concrete obstruction family inspired by the SECOND planning survivor.\nA group of weight5 with total stock18 cannot be received by K<6 or by\nK7 receivers whose original lower W>90, when every source weight>=2.\nExact same original A row sums force stock18 to be transmitted somewhere,\nbut every receiver's actual groupedQuota is zero. This is conditional on\nthese displayed original data, not a claim of full gate132 nonhit. -/\ntheorem actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (j:Fin n)\n    (weight:j.val=5) (stock:originalGroupStock M d j=18)\n    (min:∀i,2≤(d i).val)\n    (receiver:∀g,originalGroupedK b M g<6 ∨\n      (originalGroupedK b M g=7 ∧ 90<originalGroupedL b c r M g)):\n    ∀ A:Fin a→Fin a→Nat,¬ExactOriginalThirdGroupedBody b c r M d A := by\n  intro A h\n  have hh:=h;unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,row,_,_,_,ct,_,_,_,hK,hX⟩:=hh\n  have zero (g:Fin a):RectangularH3.Backwards107.groupedQuota0411 d A j g=0:=by\n    by_cases z:RectangularH3.Backwards107.groupedQuota0411 d A j g=0\n    · exact z\n    · have pos:0<RectangularH3.Backwards107.groupedQuota0411 d A j g:=by omega\n      have cap:=actual_original_third_grouped_positive_quota_implies_actual_receiver_weight_cap_dec29 b c M d A ct hK g j pos\n      rcases receiver g with small|⟨k,large⟩\n      · omega\n      · have w:=original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29\n          b c r M d A h 2 min g j pos (by omega)\n        have q:=original_quota_le_actual_same_group_stock_dec29 M d A row j g\n        rw [stock] at q\n        have hx:=hX g\n        rw [w,weight] at hx\n        omega\n  have total:=actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29 M d A row j\n  rw [stock] at total\n  simp only [zero,Finset.sum_const_zero] at total\n  omega\n\n/-- Exact display of the second necessary-only planning survivor.\nThe fixed M/weight data are bounded and explicit; no A enumeration.\nThese values are not a claim that the full original gate is false. -/\ndef planningFA113SecondM (i:Fin 13):Nat :=\n  [6,10,9,10,9,10,9,9,9,6,10,6,10].getD i.val 0\ndef planningFA113SecondD (i:Fin 13):Fin 8 :=\n  Fin.ofNat 8 ([3,6,6,6,6,6,5,5,2,3,3,3,3].getD i.val 0)\n\ntheorem planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29 :\n    ∀ A:Fin 13→Fin 13→Nat,¬ExactOriginalThirdGroupedBody 13 48 113\n      planningFA113SecondM planningFA113SecondD A := by\n  apply actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29\n    13 48 113 planningFA113SecondM planningFA113SecondD (5:Fin 8)\n  · decide\n  · decide\n  · decide\n  · decide\n\n#print axioms original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29\n#print axioms actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29\n#print axioms planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n", 'audit': 'import ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\n#check @original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29\n#print axioms original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29\n#check @actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29\n#print axioms actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29\n#check @planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29\n#print axioms planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29\n', 'source_sha': 'f390bd18caa0070a3256b047d824a31d2521a25f604a06849299d9fa3aaedadc', 'audit_sha': '89f35d14e137ede5f184670c4491367e2ded4b7114c506aa8e0ec56aaf0d20d1', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29'], 'deps': ['ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29']}]:
 n=u['module'];src=u['source'].encode();aud=u['audit'].encode()
 assert H(src)==u['source_sha'] and H(aud)==u['audit_sha']
 pathlib.Path(n+'.lean').write_bytes(src);pathlib.Path('Audit'+n+'.lean').write_bytes(aud)
 print('EXACT_D6_ORIGINAL_FIVE_SPLIT_UNIT',n,H(src),len(u['names']))
pathlib.Path('D6-local-global-exact-source-split-and-preflight-pins.json').write_text(json.dumps({'original_local_sha': 'ce5d37052ea0e6c3091ffedaa8d86af5f49b8c405079167ceb2e4ee78a2bd01a', 'preflight_local_sha': 'dfd81357788ac0e1a0215ddd3d14eb9693062e5951beeb510a04a882c8bef2e9', 'original_global_sha': 'aba79313e88899010b299a1e34fdc90cb3ba32be7e687afceeb9e1f736821f87', 'preflight_local_delta': [('    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)', '    exact Finset.single_le_sum (f:=fun z:Fin a=>A i z) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)'), ('    (∑g:Fin a,originalGroupedW d A g-max (originalGroupedL b c r M g) 0)=', '    (∑g:Fin a,(originalGroupedW d A g-max (originalGroupedL b c r M g) 0))='), ('    _ = ∑g:Fin a,originalGroupedW d A g-originalGroupedL b c r M g-max (-originalGroupedL b c r M g) 0 := by', '    _ = ∑g:Fin a,(originalGroupedW d A g-originalGroupedL b c r M g-max (-originalGroupedL b c r M g) 0) := by'), ('    _ = (∑g:Fin a,originalGroupedW d A g-originalGroupedL b c r M g)-\n          originalNegativeLowerMass b c r M := Finset.sum_sub_distrib\n    _ = _ := by rw [total];rfl', '    _ = (∑g:Fin a,(originalGroupedW d A g-originalGroupedL b c r M g))-\n          originalNegativeLowerMass b c r M :=\n      Finset.sum_sub_distrib (fun g:Fin a=>originalGroupedW d A g-originalGroupedL b c r M g)\n        (fun g=>max (-originalGroupedL b c r M g) 0)\n    _ = _ := by unfold originalResidualNonnegativeExcess; rw [total]'), ('      ∑u:Fin a,originalGroupedW d A u-max (originalGroupedL b c r M u) 0:=\n    Finset.single_le_sum (fun i _=>sub_nonneg.mpr (demand i)) (Finset.mem_univ g)', '      ∑u:Fin a,(originalGroupedW d A u-max (originalGroupedL b c r M u) 0):=\n    Finset.single_le_sum (f:=fun u:Fin a=>originalGroupedW d A u-max (originalGroupedL b c r M u) 0)\n      (fun i _=>sub_nonneg.mpr (demand i)) (Finset.mem_univ g)')], 'exact_reversed_local_source': True, 'exact_declaration_body_partition': True, 'old_hall_actual': {'module': 'ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162375594043-H3-W193-D4R3-Independent-ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'blob': '0c8c81a56c6ded60c697ee62775c5c27078e597e', 'bytes': 72556, 'sha256': 'fb479bc66a1e6fda03398a24f28d149250724338bd9a819c13d356ee3ad001f6', 'members': 42, 'raw_bytes': 139024, 'raw_sha256': '2161dd489dc21e3580ebc7c28c38593826873b9d1bdc2f7f2e31f645cfb2fa82'}, 'new_units': [{'module': 'ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29', 'source_sha': '70c47ba1dc2cf5754783c4b48f2473dc43ffad125bc755ced4124150c0b4e0f2', 'audit_sha': '63771536b7d1c993b3fd6bd0c79e15791c27fa769aab5eb5636e4ba63ce69823', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_quota_le_actual_same_group_stock_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_quota_positive_chunk_minimum_dec29'], 'deps': ['ActualOriginalThirdGroupedExactWeightedHallNecessaryDec29']}, {'module': 'ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29', 'source_sha': '715fa5e920ef0797adbf26bb323c23bf713d53acb19d0a1cc53d8a114d5a40d5', 'audit_sha': '08dac59052af2de851ea9bcf1d53487bde2a061b70371b8d22dee8ae1a5d4dba', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_grouped_total_excess_above_positive_lower_is_exact_remaining_slack_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_each_grouped_receiver_weighted_charge_in_exact_remaining_slack_interval_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29']}, {'module': 'ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29', 'source_sha': 'edf24f14c2926a8c76e6fff52c98aa2c3a775fe3d33076dc440043760fa12b56', 'audit_sha': '8abd5f69c4eb881b20ebcb12bc95a6c38730cbd89b67dd179952f74b33b12d59', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_positive_quota_weight_at_least_minimum_original_owner_weight_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29.original_grouped_small_receiver_budget_forces_single_group_congruence_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29']}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29', 'source_sha': '4234c2e780e4e3bf9e2809750085d19563b37ca30ac5ae40e176029995a29b28', 'audit_sha': '80c8fab8d848315517755b80419dca2f6e5e9c0f4a89a2bb682c3e1af947d246', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_grouped_quota_total_each_original_label_equals_group_stock_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29'], 'deps': ['ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29', 'ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29']}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29', 'source_sha': 'f390bd18caa0070a3256b047d824a31d2521a25f604a06849299d9fa3aaedadc', 'audit_sha': '89f35d14e137ede5f184670c4491367e2ded4b7114c506aa8e0ec56aaf0d20d1', 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.original_grouped_positive_heavy_group_blocks_all_other_groups_under_actual_K_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.actual_original_grouped_degree5_stock18_no_receiver_obstruction_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29.planning_FA113_second_survivor_fixed_data_has_no_original_A_witness_dec29'], 'deps': ['ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29']}]},indent=2)+'\n')


# Actual D6 LocalQuota7 complete proof objects; no replay.
actual=[{'module': 'ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162395166157-H3-W193-D6-ActualOriginalThirdGroupedLocalQuotaStockAndChunkDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 60596, 'sha256': 'c1d5c80f0b204347e57927c2d97cfc9ea7cf8bad830c1c764bf073f06aa7ac4e', 'blob': 'd67ee06e2474dfdae817fe1bae31d99e7152a974', 'members': 44, 'named_types': 2, 'raw_bytes': 90392, 'raw_sha256': '697edfb2531c4dfe47a9758a58df9bf1d3a85cc24b568f9be0a0bc6fc57cded6'}, {'module': 'ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162395166157-H3-W193-D6-ActualOriginalThirdGroupedLocalQuotaExactSlackIntervalDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 96768, 'sha256': '3fe6df07933725141eefb5940523a4476c16287ffbf2427f46983496b144b229', 'blob': 'e165894386a0970c89bb393e1a406be829cd3e51', 'members': 44, 'named_types': 2, 'raw_bytes': 229504, 'raw_sha256': '5fb6857e1065e695c48ba908a866f552fd61e83d30c56023bb1dda593665e896'}, {'module': 'ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162395166157-H3-W193-D6-ActualOriginalThirdGroupedLocalQuotaNecessaryAndCongruenceDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 130432, 'sha256': 'c936d9bcbd665f39e3f56cef7ebe1d7b1e58ddfe534cd9bd13d49c55148f52bb', 'blob': '5cd4c910303c6ccd677b97e5795618e399eadb53', 'members': 44, 'named_types': 3, 'raw_bytes': 346680, 'raw_sha256': 'a0b2c1be2683459ac83918c1c75361bc1a7015fcbe95ad63aa12447ad62dfbeb'}]
for r in actual:
 txt=get(os.environ['CAPSULE_COMMIT'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz')as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  assert ('exact_named_types='+str(r['named_types'])+'; std3; independent_K; no_cut').encode()in z.extractfile(n+'.acceptance.log').read()
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  for f in ('strict.metrics','type.metrics','kernel.metrics'):assert b'exit=0'in z.extractfile(n+'.'+f).read()
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 print('EXACT_D6R2_LOCAL7_ACTUAL_LOAD_ONLY',n,H(raw))
pathlib.Path('D6R2-original-LocalQuota7-three-actual-parents-load-only.json').write_text(json.dumps(actual,indent=2)+'\n')


# Original Global6 actual objects; no previously accepted proof replay.
for r in [{'module': 'ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162402194178-H3-W193-D6R2-ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 87084, 'sha256': '5215edca08f0e768ac2ed86d8823d974386a5e4121ca27219344ab090212af31', 'blob': 'fe2d381ccf772c3080d49c15bdc5138c82fbcb15', 'members': 46, 'named_types': 3, 'raw_bytes': 182704, 'raw_sha256': '58e3aef22f047f322d1ab63dc008c0ffeee8c8472e1e58c5404540c3f5cdd5cb'}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162402194178-H3-W193-D6R2-ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 141284, 'sha256': '4ec33574359605cf96a2dc4d48ac6ea042fe1b9360385448cc0edce585e13cdb', 'blob': '4747c29940905915a6026e707b862ad17f232615', 'members': 46, 'named_types': 3, 'raw_bytes': 404928, 'raw_sha256': '52eac277e26775c42c2642f6d903c160f36ebf88692006957dbecd7951f8a690'}]:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz')as z:
  n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines();assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  assert b'exact_named_types=3; std3; independent_K; no_cut'in z.extractfile(n+'.acceptance.log').read()
  raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 print('EXACT_D8_GLOBAL6_ACTUAL_LOAD_ONLY',n,H(raw))
# Pure7 actual objects from fixed same toolchain/Init. Exact parent indexed2 reuses same pure4.
for r in [{'module': 'H3ExactFiniteGroupQuotaKnapsackDPDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Knapsack-20261229-H3-W193-Local-Quota-Knapsack-Actual-Pure4-Exact-Complete-Bounded-States-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': 'f6843b28b8e606c95269a6f04fe2c97f61cee99f', 'bytes': 69284, 'sha256': '8f0074e7a0c2744df28d160a6631929ac3ea7306ae4f928f4b355809ac767af5', 'blob': 'cfd7c392e565ca258858eb0c3b1ea8873dca9a93', 'members': 13, 'named_types': 4, 'raw_bytes': 266976, 'raw_sha256': 'f84d24b149211138e9924301c2927429d31a0645eadeb056e8ad479a5143ecf4', 'receipt_exact_text': 'accepted 4 declarations'}, {'module': 'H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Knapsack-20261229-H3-W193-Local-Quota-Knapsack-Actual-Indexed2-Exact-Same-Fin-Vector-Both-Totals-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': 'f6843b28b8e606c95269a6f04fe2c97f61cee99f', 'bytes': 76232, 'sha256': 'e5571a27d28d5c30d4be827d6874f1f32ae50bc3319361def273e9a3234eefcc', 'blob': 'ec87c42a0b7e5240fc6705a1d99177b92beecb11', 'members': 13, 'named_types': 2, 'raw_bytes': 275128, 'raw_sha256': '42537204a71709f5e98e34d1a8f03a96dacc29283e4a6ee356d7b018d78e0cd1', 'receipt_exact_text': 'accepted 2 declarations'}, {'module': 'H3ExactMonotoneBoolFirstFalseBinaryDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Binary-Cap-20261229-H3-W193-Actual-Pure-Exact-Binary-Minimum-Safe-Local-Cap-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': '5f4d0f269bed3256f2f245221be957f5dbc15335', 'bytes': 77856, 'sha256': 'e0fa079fbf3f021e7ead4f4cdfd238d48a55706d675fa5b08fb9d4d8ebb1f25d', 'blob': '7b51fd41f621f7081d836c976a661f65687c4f81', 'members': 12, 'named_types': 1, 'raw_bytes': 284640, 'raw_sha256': '86f88b6d11ebca99fc2015bd7bf1ce1035ea91d6d69dd74bff7f5fa14e013575', 'receipt_exact_text': 'independent K exact1'}]:
 txt=get(r['commit'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz')as z:
  n=r['module'];rows=z.extractfile('./SHA256SUMS').read().decode().splitlines();assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
  ac=z.extractfile('./ACTUAL-ACCEPTANCE.txt').read();assert b'independent K'in ac and r['receipt_exact_text'].encode()in ac and (b'All exit0' in ac or b'all exit0' in ac)
  raw=z.extractfile('./'+n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  if n=='H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29':
   parent='H3ExactFiniteGroupQuotaKnapsackDPDec29';assert H(pathlib.Path(parent+'.olean').read_bytes())=='f84d24b149211138e9924301c2927429d31a0645eadeb056e8ad479a5143ecf4'
  pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 print('EXACT_D8_PURE_ACTUAL_LOAD_ONLY',n,H(raw))
for u in [{'module': 'ActualOriginalLocalQuotaExactOptionsDec29', 'source': '-- SOURCE ONLY. Exact original LOCAL quota problem, both directions.\n-- Positive local result never asserted to provide global A.\nimport H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29\nimport ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29\nimport Mathlib.Algebra.BigOperators.Fin\nopen scoped BigOperators\nopen H3ExactFiniteGroupQuotaKnapsackDPDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nnamespace RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n\n/-- The original exact integer column cost and original weighted charge.\nNo rounding approximation; positive/zero amount handled literally. -/\ndef quotaChoice (e weight q:Nat):Choice :=\n  ⟨q,(weight+1)*((q+e-1)/e),weight*q⟩\n\n/-- Same original local necessary Q domain, optionally require the actual\nspecified group amount to exceed the candidate universal cap. -/\ndef quotaOptions (e weight stock:Nat) (restricted:Bool) (cap:Nat):List Choice :=\n  ((List.range (stock+1)).filter (fun q=>decide ((q=0∨weight+1≤q)∧(restricted=true→cap<q)))).map\n    (quotaChoice e weight)\n\ntheorem exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29\n    (e weight stock:Nat) (restricted:Bool) (cap:Nat) (v:Choice):\n    v∈quotaOptions e weight stock restricted cap ↔\n      ∃ q,q≤stock∧(q=0∨weight+1≤q)∧(restricted=true→cap<q)∧quotaChoice e weight q=v := by\n  unfold quotaOptions\n  rw [List.mem_map]\n  constructor\n  · rintro ⟨q,hq,eq⟩\n    rw [List.mem_filter,List.mem_range,decide_eq_true_eq] at hq\n    exact ⟨q,by omega,hq.2.1,hq.2.2,eq⟩\n  · rintro ⟨q,hb,hmin,hres,eq⟩\n    refine ⟨q,?_,eq⟩\n    rw [List.mem_filter,List.mem_range,decide_eq_true_eq]\n    exact ⟨by omega,hmin,hres⟩\n\ndef originalGroupOptions {a n:Nat} (_b c:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (g:Fin a) (target:Fin n) (cap u:Nat):List Choice :=\n  if h:u<n then\n    quotaOptions (originalGroupedE c M g) u (originalGroupStock M d ⟨u,h⟩)\n      (decide ((⟨u,h⟩:Fin n)=target)) cap\n  else []\n\ntheorem original_group_options_exact_same_literal_group_index_dec29\n    {a n:Nat} (b c:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (g:Fin a) (target:Fin n) (cap:Nat) (j:Fin n) (v:Choice):\n    v∈originalGroupOptions b c M d g target cap j.val ↔\n      ∃ q,q≤originalGroupStock M d j ∧ (q=0∨j.val+1≤q) ∧\n        (j=target→cap<q) ∧ quotaChoice (originalGroupedE c M g) j.val q=v := by\n  unfold originalGroupOptions\n  rw [dif_pos j.isLt]\n  have same:(⟨j.val,j.isLt⟩:Fin n)=j:=Fin.ext rfl\n  rw [same,exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29]\n  constructor\n  · rintro ⟨q,hb,hc,rest,eq⟩\n    exact ⟨q,hb,hc,fun jj=>rest (decide_eq_true jj),eq⟩\n  · rintro ⟨q,hb,hc,rest,eq⟩\n    exact ⟨q,hb,hc,fun yes=>rest (of_decide_eq_true yes),eq⟩\n\n\n#print axioms exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29\n#print axioms original_group_options_exact_same_literal_group_index_dec29\nend RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n', 'audit': 'import ActualOriginalLocalQuotaExactOptionsDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n#check @exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29\n#print axioms exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29\n#check @original_group_options_exact_same_literal_group_index_dec29\n#print axioms original_group_options_exact_same_literal_group_index_dec29\n', 'source_sha': '2a83aca1609fe0d010481d8bd63bc378cdf6c305ff3cf26ddb1d9c1b5cedf9cb', 'audit_sha': '4acf4fdaeff14759536957740db7ec8bd8f82554450c030fd2398f6f71f18610', 'deps': ['H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29', 'RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.original_group_options_exact_same_literal_group_index_dec29']}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'source': '-- SOURCE ONLY. Exact original LOCAL quota problem, both directions.\n-- Positive local result never asserted to provide global A.\nimport ActualOriginalLocalQuotaExactOptionsDec29\nimport Mathlib.Algebra.BigOperators.Fin\nopen scoped BigOperators\nopen H3ExactFiniteGroupQuotaKnapsackDPDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nnamespace RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n\n/-- Exact receiver-local cap-violation checker. Negative remaining slack\nmakes the original local interval inconsistent, not a guessed empty case.\nPositive result describes a local vector only. -/\ndef exactOriginalLocalQuotaCapViolationBool {a n:Nat} (b c r:Nat) (M:Fin a→Nat)\n    (d:Fin a→Fin n) (g:Fin a) (target:Fin n) (cap:Nat):Bool :=\n  let lo:=max (originalGroupedL b c r M g) 0\n  let rem:=originalResidualNonnegativeExcess b c r M\n  if 0≤rem then exactLocalChoiceDecision (originalGroupedK b M g) lo.toNat (lo+rem).toNat\n      (indexedGroups (originalGroupOptions b c M d g target cap) 0 n)\n  else false\n\n/-- Full biconditional, same original local Q vector and all its original\nper-group and per-receiver conditions. The cap test is exact. -/\ntheorem exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (g:Fin a) (target:Fin n) (cap:Nat):\n    exactOriginalLocalQuotaCapViolationBool b c r M d g target cap=true ↔\n      ∃ Q:Fin n→Nat,LocalOriginalQuotaNecessary b c r M d g Q∧cap<Q target := by\n  let lo:=max (originalGroupedL b c r M g) 0\n  let rem:=originalResidualNonnegativeExcess b c r M\n  let e:=originalGroupedE c M g\n  let K:=originalGroupedK b M g\n  change (if 0≤rem then exactLocalChoiceDecision K lo.toNat (lo+rem).toNat\n    (indexedGroups (originalGroupOptions b c M d g target cap) 0 n) else false)=true ↔ _\n  by_cases rp:0≤rem\n  · rw [if_pos rp,exact_indexed_knapsack_decision_iff_same_Fin_vector_cost_weight_dec29]\n    have lp:0≤lo:=le_max_right _ _\n    have loEq:(lo.toNat:Int)=lo:=Int.toNat_of_nonneg lp\n    have hiEq:((lo+rem).toNat:Int)=lo+rem:=Int.toNat_of_nonneg (by omega)\n    constructor\n    · rintro ⟨v,entries,cost,low,high⟩\n      let Q:Fin n→Nat:=fun j=>(v j).amount\n      have data (j:Fin n):Q j≤originalGroupStock M d j∧\n          (Q j=0∨j.val+1≤Q j)∧(j=target→cap<Q j)∧quotaChoice e j.val (Q j)=v j:=by\n        obtain ⟨q,hb,hmin,hcap,eq⟩:=\n          (original_group_options_exact_same_literal_group_index_dec29 b c M d g target cap j _).mp (entries j)\n        have same:Q j=q:=by change (v j).amount=q;exact congrArg Choice.amount eq.symm\n        exact ⟨by rw [same];exact hb,by rw [same];exact hmin,fun jt=>by rw [same];exact hcap jt,by rw [same];exact eq⟩\n      have costeq:totalCost v=∑j:Fin n,(j.val+1)*((Q j+e-1)/e):=by\n        unfold totalCost\n        rw [List.sum_ofFn]\n        apply Finset.sum_congr rfl\n        intro j _\n        exact congrArg Choice.cost (data j).2.2.2.symm\n      have weq:totalWeight v=∑j:Fin n,j.val*Q j:=by\n        unfold totalWeight\n        rw [List.sum_ofFn]\n        apply Finset.sum_congr rfl\n        intro j _\n        exact congrArg Choice.weight (data j).2.2.2.symm\n      rw [costeq] at cost\n      rw [weq] at low high\n      refine ⟨Q,⟨fun j=>(data j).1,fun j=>(data j).2.1,cost,?_,?_⟩,(data target).2.2.1 rfl⟩\n      · change lo≤((∑j:Fin n,j.val*Q j:Nat):Int)\n        omega\n      · change ((∑j:Fin n,j.val*Q j:Nat):Int)≤lo+rem\n        omega\n    · rintro ⟨Q,h,viol⟩\n      unfold LocalOriginalQuotaNecessary at h\n      obtain ⟨bound,ch,cost,lower,upper⟩:=h\n      let v:Fin n→Choice:=fun j=>quotaChoice e j.val (Q j)\n      refine ⟨v,?_,?_,?_,?_⟩\n      · intro j\n        exact (original_group_options_exact_same_literal_group_index_dec29 b c M d g target cap j _).mpr\n          ⟨Q j,bound j,ch j,fun eq=>by rw [eq]; exact viol,rfl⟩\n      · unfold totalCost\n        rw [List.sum_ofFn]\n        exact cost\n      · unfold totalWeight\n        rw [List.sum_ofFn]\n        change lo≤((∑j:Fin n,j.val*Q j:Nat):Int) at lower\n        change lo.toNat≤∑j:Fin n,j.val*Q j\n        omega\n      · unfold totalWeight\n        rw [List.sum_ofFn]\n        change ((∑j:Fin n,j.val*Q j:Nat):Int)≤lo+rem at upper\n        change (∑j:Fin n,j.val*Q j)≤(lo+rem).toNat\n        omega\n  · rw [if_neg rp]\n    constructor\n    · intro bad;contradiction\n    · rintro ⟨Q,h,_⟩\n      unfold LocalOriginalQuotaNecessary at h\n      obtain ⟨_,_,_,lower,upper⟩:=h\n      change lo≤((∑j:Fin n,j.val*Q j:Nat):Int) at lower\n      change ((∑j:Fin n,j.val*Q j:Nat):Int)≤lo+rem at upper\n      omega\n\n\n#print axioms exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29\nend RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n', 'audit': 'import ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n#check @exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29\n#print axioms exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29\n', 'source_sha': 'bcc9923d297eec05cc0126120d0118960c1728109e996e9ce78ee23f88a03d16', 'audit_sha': '677ffa2ab335e8c8bcdc3762400c27e4fd8768bf2349bbc45d532b7ffc980113', 'deps': ['ActualOriginalLocalQuotaExactOptionsDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29']}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29', 'source': '-- SOURCE ONLY. Exact original LOCAL quota problem, both directions.\n-- Positive local result never asserted to provide global A.\nimport ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29\nimport Mathlib.Algebra.BigOperators.Fin\nopen scoped BigOperators\nopen H3ExactFiniteGroupQuotaKnapsackDPDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nnamespace RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n\n/-- This is the exact universal cap required by the original global\nstock and original forbidden-owner capacity lemmas. A false COMPLETE\nfinite checker is a proof-carrying bound; a timeout or external heuristic\nfailure is not accepted here. -/\ntheorem exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (cap:Fin n→Fin a→Nat)\n    (complete:∀ j g,exactOriginalLocalQuotaCapViolationBool b c r M d g j (cap j g)=false):\n    ExactUniversalLocalQuotaCap b c r M d cap := by\n  intro j g Q locWitness\n  by_cases bad:cap j g<Q j\n  · have yes:=(exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29\n      b c r M d g j (cap j g)).mpr ⟨Q,locWitness,bad⟩\n    rw [complete j g] at yes\n    contradiction\n  · omega\n\n#print axioms exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29\nend RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n', 'audit': 'import ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\n#check @exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29\n#print axioms exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29\n', 'source_sha': '5624326209a6ef9c87644117f2144ae644b917018261078c577099a5c4f213fa', 'audit_sha': '9e496e89440203036607fd26ab365915685dc50fa93f057a0c8e2d59dcb46aa7', 'deps': ['ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29']}, {'module': 'ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29', 'source': '-- SOURCE ONLY. Exact local cap iff no original local Q violates it,\n-- then proof-carrying true global capacity reject. A false reject is UNKNOWN.\nimport H3ExactMonotoneBoolFirstFalseBinaryDec29\nimport ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29\nopen scoped BigOperators\nopen H3ExactMonotoneBoolFirstFalseBinaryDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n\n/-- Actual local check antitone in cap: the very same original Q\nviolating larger cap also violates smaller cap. No new numerical witness. -/\ntheorem exact_original_local_quota_cap_violation_is_antitone_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (g:Fin a) (j:Fin n):\n    ∀x y,x≤y→exactOriginalLocalQuotaCapViolationBool b c r M d g j y=true→\n      exactOriginalLocalQuotaCapViolationBool b c r M d g j x=true := by\n  intro x y le hit\n  obtain ⟨Q,w,bad⟩:=(exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29 b c r M d g j y).mp hit\n  exact (exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29 b c r M d g j x).mpr\n    ⟨Q,w,by omega⟩\n\ntheorem original_local_group_stock_itself_is_always_safe_cap_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (g:Fin a) (j:Fin n):\n    exactOriginalLocalQuotaCapViolationBool b c r M d g j (originalGroupStock M d j)=false := by\n  cases e:exactOriginalLocalQuotaCapViolationBool b c r M d g j (originalGroupStock M d j) with\n  | false=>rfl\n  | true=>\n    obtain ⟨Q,w,bad⟩:=(exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29 b c r M d g j _).mp e\n    have bound:=w.1 j\n    omega\n\n\n#print axioms exact_original_local_quota_cap_violation_is_antitone_dec29\n#print axioms original_local_group_stock_itself_is_always_safe_cap_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n', 'audit': 'import ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n#check @exact_original_local_quota_cap_violation_is_antitone_dec29\n#print axioms exact_original_local_quota_cap_violation_is_antitone_dec29\n#check @original_local_group_stock_itself_is_always_safe_cap_dec29\n#print axioms original_local_group_stock_itself_is_always_safe_cap_dec29\n', 'source_sha': '9e28ed377fd90b48a9135368364134afb482bdf99f46590d652052bef01e84f7', 'audit_sha': 'afb50e7ecb79a69c9eb9cd5d4bcfe898ee7b351bb5d13a6e1fbebf7bc33ae370', 'deps': ['H3ExactMonotoneBoolFirstFalseBinaryDec29', 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.exact_original_local_quota_cap_violation_is_antitone_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.original_local_group_stock_itself_is_always_safe_cap_dec29']}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapDec29', 'source': '-- SOURCE ONLY. Exact local cap iff no original local Q violates it,\n-- then proof-carrying true global capacity reject. A false reject is UNKNOWN.\nimport ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29\nopen scoped BigOperators\nopen H3ExactMonotoneBoolFirstFalseBinaryDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n\n/-- Search only the finite original group stock range. The DP check is\nalready exact and antitone, stock is always safe. -/\ndef exactOriginalTightLocalCap {a n:Nat} (b c r:Nat) (M:Fin a→Nat)\n    (d:Fin a→Fin n) (g:Fin a) (j:Fin n):Nat :=\n  let stock:=originalGroupStock M d j\n  firstFalseBounded (exactOriginalLocalQuotaCapViolationBool b c r M d g j) (stock+1) 0 stock\n\ntheorem exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n) (g:Fin a) (j:Fin n):\n    LeastFalseInBounds (exactOriginalLocalQuotaCapViolationBool b c r M d g j) 0\n      (originalGroupStock M d j) (exactOriginalTightLocalCap b c r M d g j) := by\n  unfold exactOriginalTightLocalCap\n  apply exact_bounded_binary_first_false_is_safe_and_minimal_dec29\n  · exact exact_original_local_quota_cap_violation_is_antitone_dec29 b c r M d g j\n  · omega\n  · omega\n  · exact original_local_group_stock_itself_is_always_safe_cap_dec29 b c r M d g j\n  · intro k hk;omega\n\ntheorem actual_original_all_tight_local_caps_are_universal_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n):\n    ExactUniversalLocalQuotaCap b c r M d (fun j g=>exactOriginalTightLocalCap b c r M d g j) := by\n  apply exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29\n  intro j g\n  exact (exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29 b c r M d g j).2.2.1\n\n\n#print axioms exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29\n#print axioms actual_original_all_tight_local_caps_are_universal_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n', 'audit': 'import ActualOriginalThirdGroupedExactTightLocalCapDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n#check @exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29\n#print axioms exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29\n#check @actual_original_all_tight_local_caps_are_universal_dec29\n#print axioms actual_original_all_tight_local_caps_are_universal_dec29\n', 'source_sha': '21bf32e1c444fc48b66ff21fce3e0957bbbf3108028e37ef650d3db5b3ea37a2', 'audit_sha': '20ecbc870caf7e0256bab853f2efd915f85a0d6558d20b2d5dfcb103d4d56683', 'deps': ['ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.actual_original_all_tight_local_caps_are_universal_dec29']}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29', 'source': "-- SOURCE ONLY. Exact local cap iff no original local Q violates it,\n-- then proof-carrying true global capacity reject. A false reject is UNKNOWN.\nimport ActualOriginalThirdGroupedExactTightLocalCapDec29\nopen scoped BigOperators\nopen H3ExactMonotoneBoolFirstFalseBinaryDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nopen RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n\n/-- Pair of exact necessary capacity checks for the same original stock\nand each original owner's permitted recipient cells. Both use proved\nleast safe LOCAL caps; they do not assert global A existence. -/\ndef originalGroupedGlobalCapacityReject {a n:Nat} (b c r:Nat) (M:Fin a→Nat)\n    (d:Fin a→Fin n):Bool :=\n  decide ((∃j:Fin n,(∑g:Fin a,exactOriginalTightLocalCap b c r M d g j)<originalGroupStock M d j)∨\n    (∃i:Fin a,(∑g:Fin a,if i≠g∧finRotate a i≠g then exactOriginalTightLocalCap b c r M d g (d i) else 0)<M i))\n\n/-- Sound true rejection excludes every original A for these very same\nM and d. False means no rejection by these necessary checks, never\nclaim a real witness and never counted as a cut. -/\ntheorem original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (rank:2*b≤r) (reject:originalGroupedGlobalCapacityReject b c r M d=true):\n    ∀A:Fin a→Fin a→Nat,¬ExactOriginalThirdGroupedBody b c r M d A := by\n  intro A h\n  let cap:Fin n→Fin a→Nat:=fun j g=>exactOriginalTightLocalCap b c r M d g j\n  have complete:ExactUniversalLocalQuotaCap b c r M d cap:=actual_original_all_tight_local_caps_are_universal_dec29 b c r M d\n  unfold originalGroupedGlobalCapacityReject at reject\n  rcases of_decide_eq_true reject with ⟨j,bad⟩|⟨i,bad⟩\n  · have pay:=actual_original_global_group_stock_le_sum_of_all_proven_local_quota_caps_dec29 b c r M d A rank h cap complete j\n    change originalGroupStock M d j≤∑g:Fin a,exactOriginalTightLocalCap b c r M d g j at pay\n    omega\n  · have pay:=actual_original_every_owner_stock_le_caps_only_at_its_permitted_receivers_dec29 b c r M d A rank h cap complete i\n    change M i≤∑g:Fin a,if i≠g∧finRotate a i≠g then exactOriginalTightLocalCap b c r M d g (d i) else 0 at pay\n    omega\n\n#print axioms original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n", 'audit': 'import ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\n#check @original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29\n#print axioms original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29\n', 'source_sha': '17046322c272a7640089fe10cabb96b5428fc3c9f44f9e70641d78e705762037', 'audit_sha': 'ae0fd9db592d400a3a0905f543facb3c9b1d2881fa80f836f4b044ddb239dce1', 'deps': ['ActualOriginalThirdGroupedExactTightLocalCapDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29']}, {'module': 'ActualOriginalThirdGroupedSameLabelOwnerSubsetCapacityCutDec29', 'source': '-- SOURCE ONLY. General cut for one exact original owner-label group.\n-- No search or new owner assignment; S is a finite checkable certificate.\nimport ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29\nset_option autoImplicit false\nopen scoped BigOperators\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedLocalQuotaDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedGlobalCapsDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\nnamespace RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29\n\n/-- A cut capacity of any subset of the original same-label owners.\nEach receiver has its original proven quota cap, and no owner is permitted\nto contribute more than its own original stock, nor to either of its\noriginal forbidden cyclic receiver cells. -/\ndef originalSameLabelSubsetCutCapacity {a n:Nat} (M:Fin a→Nat)\n    (cap:Fin n→Fin a→Nat) (j:Fin n) (S:Finset (Fin a)):Nat :=\n  ∑g:Fin a,min (cap j g)\n    (∑i∈S,if i≠g∧finRotate a i≠g then M i else 0)\n\n/-- Every same-label subset of the very same original A satisfies its\nglobal cut capacity. This is stronger than only checking all owners in\na group together, or each individual owner alone. -/\ntheorem actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (A:Fin a→Fin a→Nat) (rank:2*b≤r)\n    (h:ExactOriginalThirdGroupedBody b c r M d A)\n    (cap:Fin n→Fin a→Nat) (complete:ExactUniversalLocalQuotaCap b c r M d cap)\n    (j:Fin n)(S:Finset (Fin a))(same:∀i∈S,d i=j):\n    (∑i∈S,M i)≤originalSameLabelSubsetCutCapacity M cap j S := by\n  have actual:=actual_original_third_grouped_witness_provides_each_exact_local_quota_necessary_dec29\n    b c r M d A rank h\n  have hh:=h\n  unfold ExactOriginalThirdGroupedBody at hh\n  obtain ⟨_,row,_,forbid,_,_,_,_,_,_,_⟩:=hh\n  have percap(g:Fin a):(∑i∈S,A i g)≤cap j g:=by\n    have subQuota:(∑i∈S,A i g)≤RectangularH3.Backwards107.groupedQuota0411 d A j g:=calc\n      _ = ∑i∈S,if d i=j then A i g else 0 := by\n        apply Finset.sum_congr rfl\n        intro i hi\n        rw [if_pos (same i hi)]\n      _ ≤ ∑i:Fin a,if d i=j then A i g else 0 :=\n        Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:Fin a=>if d i=j then A i g else 0)\n          (Finset.subset_univ S) (fun _ _ _=>Nat.zero_le _)\n      _ = _ := rfl\n    exact subQuota.trans (complete j g _ (actual g))\n  have perowner(g:Fin a):(∑i∈S,A i g)≤∑i∈S,if i≠g∧finRotate a i≠g then M i else 0:=by\n    apply Finset.sum_le_sum\n    intro i _\n    by_cases allow:i≠g∧finRotate a i≠g\n    · rw [if_pos allow]\n      have cell:A i g≤∑u:Fin a,A i u:=\n        Finset.single_le_sum (f:=fun u:Fin a=>A i u) (fun u _=>Nat.zero_le (A i u)) (Finset.mem_univ g)\n      rw [row i] at cell\n      exact cell\n    · rw [if_neg allow]\n      by_cases z:A i g=0\n      · rw [z]\n      · exact (allow (forbid i g (by omega))).elim\n  unfold originalSameLabelSubsetCutCapacity\n  calc\n    (∑i∈S,M i)=(∑i∈S,∑g:Fin a,A i g):=by\n      apply Finset.sum_congr rfl\n      intro i _\n      exact (row i).symm\n    _ = ∑g:Fin a,∑i∈S,A i g:=by\n      rw [Finset.sum_comm]\n    _ ≤ _ := by\n      apply Finset.sum_le_sum\n      intro g _\n      exact le_min (percap g) (perowner g)\n\n/-- Sound use of a proof-carrying finite cut on exact tight local caps.\nOnly the chosen subset is checked. A cut returned by a max-flow program\ncan be used here after exact Lean arithmetic; no search completeness\nclaim or independent local quota witness is assumed. -/\ntheorem original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29\n    {a n:Nat} (b c r:Nat) (M:Fin a→Nat) (d:Fin a→Fin n)\n    (rank:2*b≤r) (j:Fin n)(S:Finset (Fin a))\n    (same:∀i∈S,d i=j)\n    (cut:originalSameLabelSubsetCutCapacity M\n      (fun k g=>exactOriginalTightLocalCap b c r M d g k) j S < ∑i∈S,M i):\n    ∀A:Fin a→Fin a→Nat,¬ExactOriginalThirdGroupedBody b c r M d A := by\n  intro A h\n  have actual:=actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29\n    b c r M d A rank h (fun k g=>exactOriginalTightLocalCap b c r M d g k)\n    (actual_original_all_tight_local_caps_are_universal_dec29 b c r M d) j S same\n  exact (Nat.not_lt_of_ge actual) cut\n\n#print axioms actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29\n#print axioms original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29\nend RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29\n', 'audit': 'import ActualOriginalThirdGroupedSameLabelOwnerSubsetCapacityCutDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29\n#check @actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29\n#print axioms actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29\n#check @original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29\n#print axioms original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29\n', 'source_sha': 'e17219e91a44ae08c33dafe1b5d83031adec218391914efa24b09dcbdd428383', 'audit_sha': '0e9f94c2ffbdaf52322ba5f2bf0f168c53a74675581be207b4ae08cc24caeb7b', 'deps': ['ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29.actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29.original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29']}]:
 n=u['module'];s=u['source'].encode();a=u['audit'].encode();assert H(s)==u['source_sha'] and H(a)==u['audit_sha']
 pathlib.Path(n+'.lean').write_bytes(s);pathlib.Path('Audit'+n+'.lean').write_bytes(a)
 print('EXACT_D8_NEW_SOURCE',n,H(s),len(u['names']))
pathlib.Path('D8-native-original-DP-binary-subset-exact-source-pins.json').write_text(json.dumps({'original_K_sha': 'ad8da1dbeed84c382ca723d94ebab13dd530f58b5248e46ca3113d5d8e50d6fb', 'preflight_K_sha': '965bcd4fbf38676964ac35c4542a480a2f0646256a10d24b8fa15343c3f13b6d', 'K_exact_presentation_proof_edits': [('def originalGroupOptions {a n:Nat} (b c:Nat)', 'def originalGroupOptions {a n:Nat} (_b c:Nat)'), ('        have same:Q j=q:=by change (v j).amount=q;rw [←eq];rfl', '        have same:Q j=q:=by change (v j).amount=q;exact congrArg Choice.amount eq.symm'), ('        rw [←(data j).2.2.2]\n        rfl\n      have weq:', '        exact congrArg Choice.cost (data j).2.2.2.symm\n      have weq:'), ('        rw [←(data j).2.2.2]\n        rfl\n      rw [costeq]', '        exact congrArg Choice.weight (data j).2.2.2.symm\n      rw [costeq]'), ('  intro j g Q local\n', '  intro j g Q locWitness\n'), ('⟨Q,local,bad⟩', '⟨Q,locWitness,bad⟩')], 'original_B_sha': 'cef42f636518700d12417ece825d8fbf58fa077a7248437eef132c87313f2227', 'original_S_sha': 'd4731daa93400b59db6d46bb47ec7a5426ef27a538ff15c4b21b31552d1384eb', 'preflight_S_sha': 'e17219e91a44ae08c33dafe1b5d83031adec218391914efa24b09dcbdd428383', 'S_exact_explicit_operands': [('        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _=>Nat.zero_le _)', '        Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:Fin a=>if d i=j then A i g else 0)\n          (Finset.subset_univ S) (fun _ _ _=>Nat.zero_le _)'), ('        Finset.single_le_sum (fun u _=>Nat.zero_le (A i u)) (Finset.mem_univ g)', '        Finset.single_le_sum (f:=fun u:Fin a=>A i u) (fun u _=>Nat.zero_le (A i u)) (Finset.mem_univ g)')], 'inverse_exact': True, 'old_Global6': [{'module': 'ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162402194178-H3-W193-D6R2-ActualOriginalThirdGroupedGlobalGroupAndOriginalOwnerCapsDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 87084, 'sha256': '5215edca08f0e768ac2ed86d8823d974386a5e4121ca27219344ab090212af31', 'blob': 'fe2d381ccf772c3080d49c15bdc5138c82fbcb15', 'members': 46, 'named_types': 3, 'raw_bytes': 182704, 'raw_sha256': '58e3aef22f047f322d1ab63dc008c0ffeee8c8472e1e58c5404540c3f5cdd5cb'}, {'module': 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162402194178-H3-W193-D6R2-ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 141284, 'sha256': '4ec33574359605cf96a2dc4d48ac6ea042fe1b9360385448cc0edce585e13cdb', 'blob': '4747c29940905915a6026e707b862ad17f232615', 'members': 46, 'named_types': 3, 'raw_bytes': 404928, 'raw_sha256': '52eac277e26775c42c2642f6d903c160f36ebf88692006957dbecd7951f8a690'}], 'pure7': [{'module': 'H3ExactFiniteGroupQuotaKnapsackDPDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Knapsack-20261229-H3-W193-Local-Quota-Knapsack-Actual-Pure4-Exact-Complete-Bounded-States-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': 'f6843b28b8e606c95269a6f04fe2c97f61cee99f', 'bytes': 69284, 'sha256': '8f0074e7a0c2744df28d160a6631929ac3ea7306ae4f928f4b355809ac767af5', 'blob': 'cfd7c392e565ca258858eb0c3b1ea8873dca9a93', 'members': 13, 'named_types': 4, 'raw_bytes': 266976, 'raw_sha256': 'f84d24b149211138e9924301c2927429d31a0645eadeb056e8ad479a5143ecf4', 'receipt_exact_text': 'accepted 4 declarations'}, {'module': 'H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Knapsack-20261229-H3-W193-Local-Quota-Knapsack-Actual-Indexed2-Exact-Same-Fin-Vector-Both-Totals-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': 'f6843b28b8e606c95269a6f04fe2c97f61cee99f', 'bytes': 76232, 'sha256': 'e5571a27d28d5c30d4be827d6874f1f32ae50bc3319361def273e9a3234eefcc', 'blob': 'ec87c42a0b7e5240fc6705a1d99177b92beecb11', 'members': 13, 'named_types': 2, 'raw_bytes': 275128, 'raw_sha256': '42537204a71709f5e98e34d1a8f03a96dacc29283e4a6ee356d7b018d78e0cd1', 'receipt_exact_text': 'accepted 2 declarations'}, {'module': 'H3ExactMonotoneBoolFirstFalseBinaryDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Binary-Cap-20261229-H3-W193-Actual-Pure-Exact-Binary-Minimum-Safe-Local-Cap-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'commit': '5f4d0f269bed3256f2f245221be957f5dbc15335', 'bytes': 77856, 'sha256': 'e0fa079fbf3f021e7ead4f4cdfd238d48a55706d675fa5b08fb9d4d8ebb1f25d', 'blob': '7b51fd41f621f7081d836c976a661f65687c4f81', 'members': 12, 'named_types': 1, 'raw_bytes': 284640, 'raw_sha256': '86f88b6d11ebca99fc2015bd7bf1ce1035ea91d6d69dd74bff7f5fa14e013575', 'receipt_exact_text': 'independent K exact1'}], 'units': [{'module': 'ActualOriginalLocalQuotaExactOptionsDec29', 'source_sha': '2a83aca1609fe0d010481d8bd63bc378cdf6c305ff3cf26ddb1d9c1b5cedf9cb', 'audit_sha': '4acf4fdaeff14759536957740db7ec8bd8f82554450c030fd2398f6f71f18610', 'deps': ['H3ExactIndexedFiniteGroupQuotaKnapsackVectorsDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_quota_options_membership_preserves_literal_amount_cost_weight_dec29', 'RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.original_group_options_exact_same_literal_group_index_dec29']}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'source_sha': 'bcc9923d297eec05cc0126120d0118960c1728109e996e9ce78ee23f88a03d16', 'audit_sha': '677ffa2ab335e8c8bcdc3762400c27e4fd8768bf2349bbc45d532b7ffc980113', 'deps': ['ActualOriginalLocalQuotaExactOptionsDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_original_local_quota_cap_violation_bool_iff_actual_local_vector_dec29']}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29', 'source_sha': '5624326209a6ef9c87644117f2144ae644b917018261078c577099a5c4f213fa', 'audit_sha': '9e496e89440203036607fd26ab365915685dc50fa93f057a0c8e2d59dcb46aa7', 'deps': ['ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalLocalQuotaExactKnapsackDec29.exact_false_local_quota_violation_Bool_provides_universal_original_caps_dec29']}, {'module': 'ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29', 'source_sha': '9e28ed377fd90b48a9135368364134afb482bdf99f46590d652052bef01e84f7', 'audit_sha': 'afb50e7ecb79a69c9eb9cd5d4bcfe898ee7b351bb5d13a6e1fbebf7bc33ae370', 'deps': ['H3ExactMonotoneBoolFirstFalseBinaryDec29', 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.exact_original_local_quota_cap_violation_is_antitone_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.original_local_group_stock_itself_is_always_safe_cap_dec29']}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapDec29', 'source_sha': '21bf32e1c444fc48b66ff21fce3e0957bbbf3108028e37ef650d3db5b3ea37a2', 'audit_sha': '20ecbc870caf7e0256bab853f2efd915f85a0d6558d20b2d5dfcb103d4d56683', 'deps': ['ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.exact_original_tight_local_quota_cap_is_least_safe_original_bound_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.actual_original_all_tight_local_caps_are_universal_dec29']}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29', 'source_sha': '17046322c272a7640089fe10cabb96b5428fc3c9f44f9e70641d78e705762037', 'audit_sha': 'ae0fd9db592d400a3a0905f543facb3c9b1d2881fa80f836f4b044ddb239dce1', 'deps': ['ActualOriginalThirdGroupedExactTightLocalCapDec29', 'ActualOriginalThirdGroupedGlobalGroupAndForbiddenOwnerCapDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29.original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29']}, {'module': 'ActualOriginalThirdGroupedSameLabelOwnerSubsetCapacityCutDec29', 'source_sha': 'e17219e91a44ae08c33dafe1b5d83031adec218391914efa24b09dcbdd428383', 'audit_sha': '0e9f94c2ffbdaf52322ba5f2bf0f168c53a74675581be207b4ae08cc24caeb7b', 'deps': ['ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29'], 'names': ['RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29.actual_original_same_label_owner_subset_stock_le_exact_cut_capacity_dec29', 'RectangularH3.Backwards107.OriginalThirdGroupedSameLabelOwnerSubsetCapacityDec29.original_same_label_owner_subset_failed_capacity_cut_excludes_every_same_original_A_dec29']}], 'new_named': 11},indent=2)+'\n')


# D9: exactly accepted D5/D7 and D8 parents; no proof re-run, restore only.
for r in [{'commit': '168a91c70e6fb404a9916116c7d9cdbc4a89f27a', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Pure2-Complete-Bounded-Sequence-Enumeration-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactFiniteCyclicOwnerMarkEnumerationDec29', 'bytes': 103104, 'sha256': 'd531acf7bf08ab7e6e076eed5e780af79164c45e66dfe0086cf6d488230cd0aa', 'blob': '062c54bf5206e04546013a09f5c22778701dfe25', 'members': 13, 'types': 2, 'raw_bytes': 389728, 'raw_sha256': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'memberprefix': './', 'accept': 'pure', 'named_types': 2}, {'commit': '168a91c70e6fb404a9916116c7d9cdbc4a89f27a', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Indexed1-Same-Vector-Neighbors-And-Last-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactFiniteCyclicOwnerMarkListFromIndexedDec29', 'bytes': 25408, 'sha256': 'd6ee930dda791487fd45ee6ede5d7194937145b35b9eab981aaadf74b328fd87', 'blob': '1bdcdd48e247877ea5b449de81687801a27d5076', 'members': 13, 'types': 1, 'raw_bytes': 78968, 'raw_sha256': '5503fc56c39c87477f5810136548aea06df4a673e9d26cc8e34adb835db57f0b', 'memberprefix': './', 'accept': 'pure', 'named_types': 1}, {'commit': 'd5175140e9dd688282785a3a0bb2cb4099c4c9d9', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Actual-MaxFirst-Cyclic-M-Exact-Complete-Enumeration-Iff-Original-And-Max-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29', 'bytes': 36176, 'sha256': '11c1b30be4a27735b94f1ac37b9f260cebcd72acf25fa01355abeb37251473ff', 'blob': 'ba503a15e1482ec723082ef5ecebc76cfe5d51de', 'members': 13, 'types': 1, 'raw_bytes': 127120, 'raw_sha256': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a', 'memberprefix': './', 'accept': 'pure', 'named_types': 1}, {'commit': '1d6a1dd0b2b42227819079e3419fe00ce8f86066', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162349600630-H3-W193-D3ASplitR2-ActualOriginalThirdGrouped0031OwnerMarkCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 101764, 'sha256': 'eaeef3b13d73c10ab9dc367338a903a89221357fbc056bbb1ee52286a429ef9d', 'blob': '5519e92b6237afe62423173d60fa17d24c71535d', 'members': 35, 'types': 1, 'module': 'ActualOriginalThirdGrouped0031OwnerMarkCapDec29', 'raw_bytes': 280256, 'raw_sha256': 'dbd8447a55380be20910585c3c97c7dc81d927f2f2cab8a02c2358c722e61fa9', 'memberprefix': '', 'accept': 'native', 'named_types': 1}, {'commit': '7e5484ac78ca335fd319629469957b49fc4a47be', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdGrouped0031ReceiverDeficitDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 45616, 'sha256': 'c2034f8b646e6ff65cb2e041f746bd5015febc82094b298029902a87d6890921', 'blob': '2d45d72c7ee90a54f526e10f67290006c55faad1', 'members': 38, 'types': 1, 'module': 'ActualOriginalThirdGrouped0031ReceiverDeficitDec29', 'raw_bytes': 61384, 'raw_sha256': '6d5dac5c993098426e556e00d8196134b00cfa37a1df6e7d7fe82ce3dd5ba6c3', 'memberprefix': '', 'accept': 'native', 'named_types': 1}, {'commit': '7e5484ac78ca335fd319629469957b49fc4a47be', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 70448, 'sha256': '5f5144e1a13e55bfb3edeb3761b7412c9abf30942d1921b953db67846e3c3941', 'blob': '60d5790bbda49ec538210c693f2b1f3eab25241c', 'members': 38, 'types': 2, 'module': 'ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29', 'raw_bytes': 154224, 'raw_sha256': '851c958df7f53c3edb49f8402f1ddb749b6d612232ff7e955dc86e44de5b0e19', 'memberprefix': '', 'accept': 'native', 'named_types': 2}, {'module': 'ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162383298036-H3-W193-D5R2-ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'blob': 'b7cd15d840fe5e23559f2b10f37ea56ba98c58a7', 'bytes': 131808, 'sha256': 'd8beb70c1fa7f4540808ef2022b2f3b28a7327e1c26d4d6ea33e9bc3a33066c5', 'members': 44, 'named_types': 5, 'raw_bytes': 351168, 'raw_sha256': '48d6d70f2aaaea5b105025bad769a70ca0d05e8c8c101e9f9cde0ea01e50a181', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 121324, 'sha256': '4bb5385912a2430dc3ca507fcf045683ac13b7877b363869c7e6b9c39f51c884', 'blob': '36ffa8c6f7f4a0eef60b962b7a9aedaec5056c66', 'members': 46, 'named_types': 3, 'raw_bytes': 306688, 'raw_sha256': '5846a657dcea1c3a533f3e1fa15903e8f2b4d66d0adee55cc2572fcb004edcaf', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 62332, 'sha256': 'c4b043215e628eb795fb88b1155574f0f35667f948a6ff0e87216d7056112ad1', 'blob': '0f0bc4fe05b32fb2c458567acde351a422c9446c', 'members': 46, 'named_types': 1, 'raw_bytes': 88696, 'raw_sha256': 'ddcbf831068ac5107c900edd3bdfac5c81a39e100a7b38016a60b536231157d3', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Streaming-M-20261229-H3-W193-132-Actual-Exact-Streaming-Tails-And-MaxFirst-All-Original-List-Certificates-Pure2-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt', 'bytes': 64716, 'sha256': 'd175f822a2c5eb94a4b7e80a45cf7c976bdbf8c47118cf6b4022fe8753a67248', 'blob': '19e087c3393e343485fa6db94f44b57923283241', 'members': 14, 'named_types': 2, 'raw_bytes': 251464, 'raw_sha256': '9fa2b9910b18a9e002274625225debe21989e0c0307786f5faec89a21f85a0dd', 'existing_exact_parents': {'H3ExactFiniteCyclicOwnerMarkEnumerationDec29': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a'}, 'memberprefix': '', 'accept': 'stream-pure'}, {'module': 'ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162403436145-H3-W193-D7-ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 43524, 'sha256': 'b2e572a867c74ee52870ad6507ed70df62bd56b25177f7e8b6a70e3db41ab311', 'blob': '5f650f5e5411d81c17e7babff65a6157df841e9b', 'members': 47, 'named_types': 1, 'raw_bytes': 14024, 'raw_sha256': '33753050f04d3e3783fe1eea9f1c15a642b42dcf982e3ea14aba09d1929f5cfb', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaExactOptionsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaExactOptionsDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 79572, 'sha256': 'd5e4d3ab81f98e3b5f2b465190ca17e0868754076a270cbe4897393c97242492', 'blob': '702b9ce6836a631eaafd44589ed7f7abf3631d8e', 'members': 47, 'named_types': 2, 'raw_bytes': 160048, 'raw_sha256': 'e9da3203f16a31ad1c729d548250c1438485a872581d1c8a6572065174398d9a', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 107472, 'sha256': '330a307592fa1328d2b22237b0db5886040b24e8204239f2fdbbf167136d69ec', 'blob': 'ff95f73ddd5178375ad4993b4fbbb86a47a5e206', 'members': 47, 'named_types': 1, 'raw_bytes': 253864, 'raw_sha256': '1a9fb9acacc1eefee85b18b1c414cf0367a56cc671ceb69526b1cbf7407ad22c', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 50320, 'sha256': 'ede59a7021528dce2b21fc4cb2c5b4ec441bdecdd03335c689af5082a287106d', 'blob': '139a351eaec84100e7ec379c94b46603e2621e60', 'members': 47, 'named_types': 1, 'raw_bytes': 35864, 'raw_sha256': '824a208cc720e9d03f6814a7ca9e785036ac656c2ccdf803035c2444c41f1a0a', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 57044, 'sha256': 'bd38ed342e6c44386c1877136a125275a966cd0bc68d8647ae99e04abfb4afad', 'blob': '281f881f1fe7a1807cf2a106ef9d276c6d523160', 'members': 47, 'named_types': 2, 'raw_bytes': 61072, 'raw_sha256': 'bc5b3a98c39ccfbe5b8c65b5545ecea5c616eb3ea4f5d7729403036170cafe71', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactTightLocalCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 56308, 'sha256': 'c727941e071e52eb761ffcf7aa89aa4e07ecd0cf7b991058829a7a31de9d730f', 'blob': '04ecd271b94f251220cb7136c639c9ddcb8b9555', 'members': 47, 'named_types': 2, 'raw_bytes': 61512, 'raw_sha256': '15e5932b2e93f28cc8a4b7ca660774a7f54dcdc8f38fa638fb1ac0a672e18223', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 63252, 'sha256': '778166463538cb08cc7a2146ba9d36a9106fffaf4452a204e54e6200b42a82d0', 'blob': '8fb66f8eb325a4744abfc61747cf77167ac8c20b', 'members': 47, 'named_types': 1, 'raw_bytes': 94424, 'raw_sha256': 'dab1f13b3f3a8e9486417f81d6c3e5609cdcb6a94e4c0adae0ae742edbfc8dec', 'memberprefix': '', 'accept': 'native'}]:
 n=r['module'];dst=pathlib.Path(n+'.olean')
 if dst.exists():
  assert H(dst.read_bytes())==r['raw_sha256'] and pathlib.Path(n+'.restored-K-accepted').is_file()
  print('D9_EXISTING_ACTUAL_PARENT_ALREADY_EXACT',n,r['raw_sha256']);continue
 txt=get(r.get('commit') or os.environ['CAPSULE_COMMIT'],r['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
 rawarchive=base64.b64decode(b''.join(txt.split()),validate=True);assert len(rawarchive)==r['bytes'] and H(rawarchive)==r['sha256']
 with tarfile.open(fileobj=io.BytesIO(rawarchive),mode='r:xz') as z:
  p0=r['memberprefix'];ism=r['accept']
  sums=p0+('SHA256SUMS' if ism!='native' else n+'.SHA256SUMS')
  rows=z.extractfile(sums).read().decode().splitlines()
  assert len(rows)==r['members'] and all(H(z.extractfile(p0+f).read())==h for h,f in [row.split('  ',1)for row in rows])
  if ism=='native':
   assert ('exact_named_types='+str(r['named_types'])+'; std3; independent_K; no_cut').encode() in z.extractfile(n+'.acceptance.log').read()
   for f in ('strict.metrics','type.metrics','kernel.metrics'):assert b'exit=0' in z.extractfile(n+'.'+f).read()
  else:
   accept=z.extractfile(p0+'ACTUAL-ACCEPTANCE.txt').read();assert b'independent K' in accept
   if ism=='pure':assert b'actual'in accept.lower() and b'accepted '+str(r['named_types']).encode()+b' declaration' in accept
   else:
    assert ism=='stream-pure' and b'new exact2 pure streaming equivalence'in accept
    for dn,h in r['existing_exact_parents'].items():assert H(pathlib.Path(dn+'.olean').read_bytes())==h
  raw=z.extractfile(p0+n+'.olean').read()
  assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
  dst.write_bytes(raw);pathlib.Path(n+'.restored-K-accepted').write_text(H(raw)+'\n')
 print('D9_RESTORED_EXACT_ACTUAL_PARENT_ONLY',n,H(raw))
u={'module': 'ActualOriginalGrouped132ExactGlobalRejectStreamingDirectConsumersDec29', 'source': '-- SOURCE ONLY, consumes the exact D8 original global reject (pending).\n-- No certificate calculation, no original predicate false asserted.\nimport ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29\nimport ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29\nset_option autoImplicit false\nopen H3ExactFiniteCyclicOwnerMarkEnumerationDec29\nopen RectangularH3.Backwards107.OriginalThirdExactGroupedSignedSlackDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicMarksDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedNativeCyclicRotationDec29\nopen RectangularH3.Backwards107.OriginalThirdGroupedExactGlobalRejectDec29\nnamespace RectangularH3.Backwards107\n\n/-- Exactly the original local/global cap checker on the same list M and\nforced label d. The full original body is not redefined or weakened. -/\ndef originalGroupedGlobalRejectForMarkListDec29 (a b c r:Nat) (xs:List Nat):Bool :=\n  originalGroupedGlobalCapacityReject b c r\n    (originalMFromMarkList (a:=a) xs) (originalDFromMarkList (a:=a) b xs)\n\ntheorem original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29\n    (a b c r:Nat) (xs:List Nat) (rank:2*b≤r)\n    (hit:originalGroupedGlobalRejectForMarkListDec29 a b c r xs=true):\n    ∀A:Fin a→Fin a→Nat,¬ExactOriginalThirdGroupedBody b c r\n      (originalMFromMarkList (a:=a) xs) (originalDFromMarkList (a:=a) b xs) A := by\n  exact original_grouped_global_capacity_reject_true_excludes_every_same_original_A_dec29\n    b c r (originalMFromMarkList (a:=a) xs) (originalDFromMarkList (a:=a) b xs) rank hit\n\n/-- Generic proof-carrying original gate132 exclusion, only after ALL\nexact finite mark-list tests return true. The cap is proved about the\nsame full original witness, not an independently chosen numerical cap. -/\ntheorem original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29\n    (a b c cap:Nat) (rank:2*b≤RectangularH3.expected a b c)\n    (capProof:∀ (M:Fin a→Nat) (n:Nat) (d:Fin a→Fin n) (A:Fin a→Fin a→Nat),\n      ExactOriginalThirdGroupedBody b c (RectangularH3.expected a b c) M d A→∀i,M i≤cap)\n    (all:streamingMaxFirstAll b c cap (RectangularH3.expected a b c)\n      (originalGroupedGlobalRejectForMarkListDec29 a b c (RectangularH3.expected a b c)) a=true):\n    ¬thirdExactGroupedHit0031 a b c := by\n  apply actual_original_grouped132_nonhit_of_all_exact_max_first_mark_list_certificates_dec29 a b c cap capProof\n  intro xs hx\n  have hit:=(exact_streaming_max_first_all_iff_every_original_list_certificate_dec29\n    b c cap (RectangularH3.expected a b c)\n      (originalGroupedGlobalRejectForMarkListDec29 a b c (RectangularH3.expected a b c)) a).mp all xs hx\n  exact original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29\n    a b c (RectangularH3.expected a b c) xs rank hit\n\n/-- Unconditional safe ORIGINAL bound M_i≤b is literally an existing\noriginal body conjunct; no additional geometric input is imposed. -/\ntheorem original_grouped132_nonhit_of_streaming_all_exact_global_rejects_with_literal_b_cap_dec29\n    (a b c:Nat) (rank:2*b≤RectangularH3.expected a b c)\n    (all:streamingMaxFirstAll b c b (RectangularH3.expected a b c)\n      (originalGroupedGlobalRejectForMarkListDec29 a b c (RectangularH3.expected a b c)) a=true):\n    ¬thirdExactGroupedHit0031 a b c := by\n  apply original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29 a b c b rank _ all\n  intro M n d A body\n  unfold ExactOriginalThirdGroupedBody at body\n  obtain ⟨_,_,_,_,bm,_,_,_,_,_,_⟩:=body\n  exact bm\n\n/-- Exact FA113 final interface using the stronger already actual M≤10 bound.\nOnly a true COMPLETE streaming checker remains. A false result means the\nchosen necessary test did not reject all candidates, not an actual witness. -/\ntheorem actual_FA113_original_gate132_nonhit_of_streaming_all_exact_global_rejects_M10_dec29\n    (all:streamingMaxFirstAll 13 48 10 113\n      (originalGroupedGlobalRejectForMarkListDec29 13 13 48 113) 13=true):\n    ¬thirdExactGroupedHit0031 13 13 48 := by\n  apply actual_FA113_original_gate132_nonhit_of_streaming_all_exact_M10_certificates_dec29\n    (originalGroupedGlobalRejectForMarkListDec29 13 13 48 113) _ all\n  intro xs _ hit\n  exact original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29\n    13 13 48 113 xs (by decide) hit\n\nend RectangularH3.Backwards107\n', 'audit': 'import ActualOriginalGrouped132ExactGlobalRejectStreamingDirectConsumersDec29\nset_option pp.explicit true\nset_option pp.universes false\nset_option pp.fullNames true\nopen RectangularH3.Backwards107\n#check @original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29\n#print axioms original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29\n#check @original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29\n#print axioms original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29\n#check @original_grouped132_nonhit_of_streaming_all_exact_global_rejects_with_literal_b_cap_dec29\n#print axioms original_grouped132_nonhit_of_streaming_all_exact_global_rejects_with_literal_b_cap_dec29\n#check @actual_FA113_original_gate132_nonhit_of_streaming_all_exact_global_rejects_M10_dec29\n#print axioms actual_FA113_original_gate132_nonhit_of_streaming_all_exact_global_rejects_M10_dec29\n', 'source_sha': '9685f5ec3577a0d88f421b48bb6756ca25a0803e68ec50461937a5c623d7a754', 'audit_sha': '8cb49d1d97f18d4c1261f164f4dcac0a1d51aa1b85aed248a79a2808611069ed'}
n=u['module'];s=u['source'].encode();a=u['audit'].encode();assert H(s)==u['source_sha'] and H(a)==u['audit_sha']
pathlib.Path(n+'.lean').write_bytes(s);pathlib.Path('Audit'+n+'.lean').write_bytes(a)
pathlib.Path('D9-exact-direct-streaming-D8-D7-actual-parent-pins.json').write_text(json.dumps({'parent_D8_launcher_sha': '286ce56623b823651bbf688908c345782f9f1399d2f826b8f3991e89ac971062', 'all_actual_parents_load_only': [{'commit': '168a91c70e6fb404a9916116c7d9cdbc4a89f27a', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Pure2-Complete-Bounded-Sequence-Enumeration-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactFiniteCyclicOwnerMarkEnumerationDec29', 'bytes': 103104, 'sha256': 'd531acf7bf08ab7e6e076eed5e780af79164c45e66dfe0086cf6d488230cd0aa', 'blob': '062c54bf5206e04546013a09f5c22778701dfe25', 'members': 13, 'types': 2, 'raw_bytes': 389728, 'raw_sha256': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'memberprefix': './', 'accept': 'pure', 'named_types': 2}, {'commit': '168a91c70e6fb404a9916116c7d9cdbc4a89f27a', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Cyclic-Original-M-Actual-Indexed1-Same-Vector-Neighbors-And-Last-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactFiniteCyclicOwnerMarkListFromIndexedDec29', 'bytes': 25408, 'sha256': 'd6ee930dda791487fd45ee6ede5d7194937145b35b9eab981aaadf74b328fd87', 'blob': '1bdcdd48e247877ea5b449de81687801a27d5076', 'members': 13, 'types': 1, 'raw_bytes': 78968, 'raw_sha256': '5503fc56c39c87477f5810136548aea06df4a673e9d26cc8e34adb835db57f0b', 'memberprefix': './', 'accept': 'pure', 'named_types': 1}, {'commit': 'd5175140e9dd688282785a3a0bb2cb4099c4c9d9', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Cyclic-M-20261229-H3-W193-Actual-MaxFirst-Cyclic-M-Exact-Complete-Enumeration-Iff-Original-And-Max-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt', 'module': 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29', 'bytes': 36176, 'sha256': '11c1b30be4a27735b94f1ac37b9f260cebcd72acf25fa01355abeb37251473ff', 'blob': 'ba503a15e1482ec723082ef5ecebc76cfe5d51de', 'members': 13, 'types': 1, 'raw_bytes': 127120, 'raw_sha256': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a', 'memberprefix': './', 'accept': 'pure', 'named_types': 1}, {'commit': '1d6a1dd0b2b42227819079e3419fe00ce8f86066', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162349600630-H3-W193-D3ASplitR2-ActualOriginalThirdGrouped0031OwnerMarkCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 101764, 'sha256': 'eaeef3b13d73c10ab9dc367338a903a89221357fbc056bbb1ee52286a429ef9d', 'blob': '5519e92b6237afe62423173d60fa17d24c71535d', 'members': 35, 'types': 1, 'module': 'ActualOriginalThirdGrouped0031OwnerMarkCapDec29', 'raw_bytes': 280256, 'raw_sha256': 'dbd8447a55380be20910585c3c97c7dc81d927f2f2cab8a02c2358c722e61fa9', 'memberprefix': '', 'accept': 'native', 'named_types': 1}, {'commit': '7e5484ac78ca335fd319629469957b49fc4a47be', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdGrouped0031ReceiverDeficitDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 45616, 'sha256': 'c2034f8b646e6ff65cb2e041f746bd5015febc82094b298029902a87d6890921', 'blob': '2d45d72c7ee90a54f526e10f67290006c55faad1', 'members': 38, 'types': 1, 'module': 'ActualOriginalThirdGrouped0031ReceiverDeficitDec29', 'raw_bytes': 61384, 'raw_sha256': '6d5dac5c993098426e556e00d8196134b00cfa37a1df6e7d7fe82ce3dd5ba6c3', 'memberprefix': '', 'accept': 'native', 'named_types': 1}, {'commit': '7e5484ac78ca335fd319629469957b49fc4a47be', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162365430653-H3-W193-D3ASplitR4-ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 70448, 'sha256': '5f5144e1a13e55bfb3edeb3761b7412c9abf30942d1921b953db67846e3c3941', 'blob': '60d5790bbda49ec538210c693f2b1f3eab25241c', 'members': 38, 'types': 2, 'module': 'ActualOriginalThirdExactGrouped0031SignedSlackAndOwnerCapDec29', 'raw_bytes': 154224, 'raw_sha256': '851c958df7f53c3edb49f8402f1ddb749b6d612232ff7e955dc86e44de5b0e19', 'memberprefix': '', 'accept': 'native', 'named_types': 2}, {'module': 'ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162383298036-H3-W193-D5R2-ActualOriginalThirdGroupedEveryWitnessInCyclicMarkListDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'blob': 'b7cd15d840fe5e23559f2b10f37ea56ba98c58a7', 'bytes': 131808, 'sha256': 'd8beb70c1fa7f4540808ef2022b2f3b28a7327e1c26d4d6ea33e9bc3a33066c5', 'members': 44, 'named_types': 5, 'raw_bytes': 351168, 'raw_sha256': '48d6d70f2aaaea5b105025bad769a70ca0d05e8c8c101e9f9cde0ea01e50a181', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualOriginalThirdGrouped132ExactOwnerRotationAndMaxFirstCoverageDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 121324, 'sha256': '4bb5385912a2430dc3ca507fcf045683ac13b7877b363869c7e6b9c39f51c884', 'blob': '36ffa8c6f7f4a0eef60b962b7a9aedaec5056c66', 'members': 46, 'named_types': 3, 'raw_bytes': 306688, 'raw_sha256': '5846a657dcea1c3a533f3e1fa15903e8f2b4d66d0adee55cc2572fcb004edcaf', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162389305880-H3-W193-D5R3-ActualFA113OriginalGate132ExactMaximumFirstMarkListM10ConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'bytes': 62332, 'sha256': 'c4b043215e628eb795fb88b1155574f0f35667f948a6ff0e87216d7056112ad1', 'blob': '0f0bc4fe05b32fb2c458567acde351a422c9446c', 'members': 46, 'named_types': 1, 'raw_bytes': 88696, 'raw_sha256': 'ddcbf831068ac5107c900edd3bdfac5c81a39e100a7b38016a60b536231157d3', 'commit': 'df2af3cf236b6f8ef05773823fa98cc541cb6cba', 'memberprefix': '', 'accept': 'native'}, {'module': 'H3ExactStreamingMaxFirstCyclicMarksCertificatesDec29', 'commit': '4221b17d3b4115a053c7474cbc688f068cfbd50e', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-Streaming-M-20261229-H3-W193-132-Actual-Exact-Streaming-Tails-And-MaxFirst-All-Original-List-Certificates-Pure2-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt', 'bytes': 64716, 'sha256': 'd175f822a2c5eb94a4b7e80a45cf7c976bdbf8c47118cf6b4022fe8753a67248', 'blob': '19e087c3393e343485fa6db94f44b57923283241', 'members': 14, 'named_types': 2, 'raw_bytes': 251464, 'raw_sha256': '9fa2b9910b18a9e002274625225debe21989e0c0307786f5faec89a21f85a0dd', 'existing_exact_parents': {'H3ExactFiniteCyclicOwnerMarkEnumerationDec29': '7169ea030b8fdbb2287c4804ce5e5bd0901a300f7e48d3467c1c26edd0915bba', 'H3ExactCyclicOwnerMarksMaxFirstPruningDec29': '203f70b884f25fe5fb690a38626d8474f4dfdf996a15b3c50ba2c400f8fd099a'}, 'memberprefix': '', 'accept': 'stream-pure'}, {'module': 'ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162403436145-H3-W193-D7-ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': '30bf7e0c150de87e0acd7d280e172ebbea398096', 'bytes': 43524, 'sha256': 'b2e572a867c74ee52870ad6507ed70df62bd56b25177f7e8b6a70e3db41ab311', 'blob': '5f650f5e5411d81c17e7babff65a6157df841e9b', 'members': 47, 'named_types': 1, 'raw_bytes': 14024, 'raw_sha256': '33753050f04d3e3783fe1eea9f1c15a642b42dcf982e3ea14aba09d1929f5cfb', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaExactOptionsDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaExactOptionsDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 79572, 'sha256': 'd5e4d3ab81f98e3b5f2b465190ca17e0868754076a270cbe4897393c97242492', 'blob': '702b9ce6836a631eaafd44589ed7f7abf3631d8e', 'members': 47, 'named_types': 2, 'raw_bytes': 160048, 'raw_sha256': 'e9da3203f16a31ad1c729d548250c1438485a872581d1c8a6572065174398d9a', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaCapViolationExactKnapsackBoolCoreDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 107472, 'sha256': '330a307592fa1328d2b22237b0db5886040b24e8204239f2fdbbf167136d69ec', 'blob': 'ff95f73ddd5178375ad4993b4fbbb86a47a5e206', 'members': 47, 'named_types': 1, 'raw_bytes': 253864, 'raw_sha256': '1a9fb9acacc1eefee85b18b1c414cf0367a56cc671ceb69526b1cbf7407ad22c', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalLocalQuotaCapViolationExactKnapsackBoolDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 50320, 'sha256': 'ede59a7021528dce2b21fc4cb2c5b4ec441bdecdd03335c689af5082a287106d', 'blob': '139a351eaec84100e7ec379c94b46603e2621e60', 'members': 47, 'named_types': 1, 'raw_bytes': 35864, 'raw_sha256': '824a208cc720e9d03f6814a7ca9e785036ac656c2ccdf803035c2444c41f1a0a', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactLocalQuotaSafeCapAntitoneDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 57044, 'sha256': 'bd38ed342e6c44386c1877136a125275a966cd0bc68d8647ae99e04abfb4afad', 'blob': '281f881f1fe7a1807cf2a106ef9d276c6d523160', 'members': 47, 'named_types': 2, 'raw_bytes': 61072, 'raw_sha256': 'bc5b3a98c39ccfbe5b8c65b5545ecea5c616eb3ea4f5d7729403036170cafe71', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactTightLocalCapDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 56308, 'sha256': 'c727941e071e52eb761ffcf7aa89aa4e07ecd0cf7b991058829a7a31de9d730f', 'blob': '04ecd271b94f251220cb7136c639c9ddcb8b9555', 'members': 47, 'named_types': 2, 'raw_bytes': 61512, 'raw_sha256': '15e5932b2e93f28cc8a4b7ca660774a7f54dcdc8f38fa638fb1ac0a672e18223', 'memberprefix': '', 'accept': 'native'}, {'module': 'ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/H3-W193-D8-ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29-Strict-Type-IndK-Dec29.tar.xz.b64.txt', 'commit': None, 'bytes': 63252, 'sha256': '778166463538cb08cc7a2146ba9d36a9106fffaf4452a204e54e6200b42a82d0', 'blob': '8fb66f8eb325a4744abfc61747cf77167ac8c20b', 'members': 47, 'named_types': 1, 'raw_bytes': 94424, 'raw_sha256': 'dab1f13b3f3a8e9486417f81d6c3e5609cdcb6a94e4c0adae0ae742edbfc8dec', 'memberprefix': '', 'accept': 'native'}], 'new_source_sha': '9685f5ec3577a0d88f421b48bb6756ca25a0803e68ec50461937a5c623d7a754', 'new_audit_sha': '8cb49d1d97f18d4c1261f164f4dcac0a1d51aa1b85aed248a79a2808611069ed', 'new_names': ['RectangularH3.Backwards107.original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29', 'RectangularH3.Backwards107.original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29', 'RectangularH3.Backwards107.original_grouped132_nonhit_of_streaming_all_exact_global_rejects_with_literal_b_cap_dec29', 'RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_streaming_all_exact_global_rejects_M10_dec29'], 'new_named_types': 4, 'activation_id': 'fbfc-w193-d9-streaming-exact-direct', 'numerical_certificate_run': False},indent=2)+'\n')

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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log source/exact-original-93-132-four-definitions.log source/exact-original-GroupedBudget0411.log "$S.SHA256SUMS" "$S.acceptance.log" mathlib-raw-facet-check.log extra-grouped-stock-facets.tsv audit-presentation-only-preflight.json minimal-ring-import-closure-check.log observed-ring-import-only.json Scope4_exact_original_graph_metadata.log D3A-actual-original-selected6-load-only.log exact-split-original-declaration-source-pins.json split-stage-parent-load-only.log D3A-actual-93-four-load-only.log ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29.SHA256SUMS ActualOriginalActiveGrouped0411ImpliesThirdExactGrouped0031Dec29.acceptance.log D3AsplitR2-observed-two-unit-repairs.json D3AsplitR2-executable-source-unchanged-audit.json actual-literal-and-four-core-load-only.json source-split-exact-import-only-original-sha.json minimal-fin-pi-closure-check.log fin-pi-static-closure.log D4R2-exact-observed-range-and-Hall-arguments-audit.json pure8-old-actual-load-only.json D4R2-and-signed-total-four-actual-parents-load-only.json D6-Hall-last1-original-actual-load-only.json D6-local-global-exact-source-split-and-preflight-pins.json D6R2-exact-genuine-prior93-restored-marker.json D6R2-original-LocalQuota7-three-actual-parents-load-only.json D8-native-original-DP-binary-subset-exact-source-pins.json D9-exact-direct-streaming-D8-D7-actual-parent-pins.json)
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
# D6 actual LocalQuota7 three restored only; no proof replay.
run_checked ActualOriginalGrouped132ExactGlobalRejectStreamingDirectConsumersDec29 H3-W193-D9-ActualOriginalGrouped132ExactGlobalRejectStreamingDirectConsumersDec29-Strict-Type-IndK-Dec29.tar.xz 'ActualOriginalThirdGroupedExactTightLocalCapsAndGlobalCapacityRejectDec29 ActualFA113OriginalGate132ExactStreamingM10CertificateConsumerDec29' RectangularH3.Backwards107.original_grouped_global_reject_true_excludes_every_original_A_at_same_mark_list_dec29 RectangularH3.Backwards107.original_grouped132_nonhit_of_streaming_all_exact_global_rejects_dec29 RectangularH3.Backwards107.original_grouped132_nonhit_of_streaming_all_exact_global_rejects_with_literal_b_cap_dec29 RectangularH3.Backwards107.actual_FA113_original_gate132_nonhit_of_streaming_all_exact_global_rejects_M10_dec29
printf 'EXACT_W193_D9_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
