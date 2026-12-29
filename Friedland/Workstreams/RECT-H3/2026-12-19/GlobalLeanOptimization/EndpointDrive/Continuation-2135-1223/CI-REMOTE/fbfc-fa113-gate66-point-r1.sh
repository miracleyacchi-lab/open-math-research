#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-fa113-gate66-point-r1'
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
  "gate66_source": {
    "archive": "H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz",
    "bytes": 122604,
    "sha256": "66d248e16d102b42a15e9fb2774ffee0b01b514297521c60664be3620037a29b",
    "library_file_id": "libfile_fde3_f-42634ce0f99481918863db1f8c57c1c0_d793ecd50af08191a0a41d7e23b43661",
    "file_id": "file_00000000ca0c9212af72f1f0289ef082",
    "encoding": "ordered independently base64 encoded raw parts",
    "parts": [
      {
        "name": "H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part000.b64.txt",
        "bytes": 32768,
        "sha256": "79d34e993f719685d922b38336a64bf2ad90c1ecdce058f098b2ce5ea2e719d8",
        "encoded_bytes": 43693,
        "encoded_sha256": "719ac834d7a09d8eaeb67824f8e47cfac29400836b40b86c64b2c512d85544d7",
        "git_blob": "6f4508e67b4bc30970744f28f4d5c12e862b69de",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part000.b64.txt"
      },
      {
        "name": "H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part001.b64.txt",
        "bytes": 32768,
        "sha256": "cef9818700e44d94d37a017f4ff487e6cb95d609e4b72f0a2c3af6b5d4615c26",
        "encoded_bytes": 43693,
        "encoded_sha256": "a133911b18f5e0de5e7169657c507376b78c5f6c80b9a922475e0fa0db04438c",
        "git_blob": "c5427c74029518dfddc89a19293e58aeb939a680",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part001.b64.txt"
      },
      {
        "name": "H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part002.b64.txt",
        "bytes": 32768,
        "sha256": "ee9c61377d819332ebd46799a8ca78ffcafb054c951189811a3b1eb41de228c4",
        "encoded_bytes": 43693,
        "encoded_sha256": "a452dd917168b12110724b3746d1cbae34666e78645dffcb8d988c74becd530c",
        "git_blob": "b446dba4c202203a710f55b4d585d0e8699dfd64",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part002.b64.txt"
      },
      {
        "name": "H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part003.b64.txt",
        "bytes": 24300,
        "sha256": "54a5c30608500e41bac00b6ac6bb72c39d5b14424a0bbcf76b01bf408e86209c",
        "encoded_bytes": 32401,
        "encoded_sha256": "d1954613dd4310b6c95ea320362335d20ae7ad3ee8752c94bf287c62bfe060f4",
        "git_blob": "92db6c1c1519d5cf0c76f6045db779b5bda9ea17",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-PureNumericRoster1858-Exact-AllOwner-Necessary-Eight-Rank-Budget-Source-Only-Dec29.tar.xz.part003.b64.txt"
      }
    ]
  },
  "gate66_raw_pins": {
    "PureNumericRoster1858.olean": "22712aa32573be2f8c5fd2ae7db2657e5c9a56ca684331a5861f5669201a4e4d",
    "OfficialPureNumericRoster1858.olean": "983696452362eb61670c2b2590dd5674d7dd1f3ceaaa7d904c055e381afee9c0"
  },
  "gate66_proof_source_import_only": {
    "old_sha256": "cc79c4bd872c4eb4e7f78052fc0c99afd36d122df2a0ca0c6f986b2a7f4d8e9e",
    "new_sha256": "2917398972630426c193b94b3d66b5b7fefc0cc2a1fb10de96bec883174c7bfb",
    "added_import": "Mathlib.Algebra.Order.BigOperators.Group.Finset"
  },
  "new_stock_direct_pins": {
    "source": {
      "Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean": "1305c143ee5528281992dc083faa3c881c2e7c0f3d09b127de4f58987182d1f2",
      "Mathlib/Algebra/Order/BigOperators/Group/Finset.lean": "6a8daafb9e3b8b6ac48a696661c99a2d10dce57f48907ae18280914bf0ac639f"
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
      }
    ]
  },
  "audit_presentation_only_after_D1_observed": [
    {
      "name": "AuditActualOriginalPureNumericRoster1858BudgetNecessaryDec29.lean",
      "old_sha": "2b09e9ca2440f760af71821caa16bae2fead581d12805ae4c64e7b05c7806172",
      "new_sha": "fcf1f5678617c0780f1b8b2e3456c65ca18715846bafce1e446e268cce58098f"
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
  "D2_actual_selected17_load_only": {
    "commit": "91329b46e72af56ee682bc2a6592b2dd3582d266",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162326648398-H3-W193-Exact-Original-PureNumericRoster1858-Structure-And-Used-Projections-Kernel-Generated-Type-IndK-Dec29D2.tar.xz.b64.txt",
    "bytes": 36064,
    "sha256": "39e7cdc3d1eca86efafdd7f40753afcf5fbf46efddb6b4b430112b5ee7f0f8ea",
    "blob": "fca29b8349eb0b33150b38891f85b16e5ab82b62",
    "members": 23,
    "raw_bytes": 80504,
    "raw_sha256": "85dbd0793fa3d0efdcbbdab9f08496c29fe2071886a14103376c778c2f4d44d5",
    "module": "SelectedExactOriginalPureNumericRoster1858ForBudgetDec29"
  },
  "observed_minimal_ring_import_only": {
    "name": "ActualOriginalPureNumericRoster1858BudgetNecessaryDec29.lean",
    "old_sha": "2917398972630426c193b94b3d66b5b7fefc0cc2a1fb10de96bec883174c7bfb",
    "new_sha": "6a08a9308a0a2492d47165ecaec46c3cde1301526f173f3c8155503b6cdea7f9",
    "added_import": "import Mathlib.Algebra.BigOperators.Ring.Finset"
  },
  "D2R3_observed_linter_only": {
    "name": "ActualOriginalPureNumericRoster1858BudgetNecessaryDec29.lean",
    "old_sha": "6a08a9308a0a2492d47165ecaec46c3cde1301526f173f3c8155503b6cdea7f9",
    "new_sha": "7582ad88f0a76398e9e17c864117176221e08dc1847f5333cbafd065f8216f85",
    "exact_replacements": [
      [
        " <;> omega",
        "; omega"
      ],
      [
        " <;> ac_rfl",
        "; ac_rfl"
      ]
    ],
    "previous_actual_job": 162331173556,
    "previous_stock_4716": "f5c08fe8e18ac4335d87a5472e92807e7d68289727e7714a5535657803dfc900"
  },
  "FA113_gate66_actual_budget_parent_load_only": {
    "commit": "5f4b84fbf3e0f1b5a48d13858ab136105cf0ee25",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162335151922-H3-W193-Actual-Original-PureNumericRoster1858-EightRankBudget-Strict-Type-IndK-Dec29D2R3.tar.xz.b64.txt",
    "sha256": "43fd3b6077161c50256359b8af506abd9291e41e4ef5558b9855423bbaeaf09a",
    "bytes": 64048,
    "blob": "13ef7e4c353ce46ce3d3536944cc589f4f121bfa",
    "members": 27,
    "module": "ActualOriginalPureNumericRoster1858BudgetNecessaryDec29",
    "raw_sha256": "63690a82feb74d99702ff22d5a4b3a87157218f3df75ef2be72fab84c1ad12a7"
  },
  "FA113_gate66_exact_point_new_source": {
    "commit": "5f4b84fbf3e0f1b5a48d13858ab136105cf0ee25",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-W193-D3AScope4-Exact-Original-Provider-Target6-Launcher-And-FA113-Gate66-Point-Consumer-Source-Only-Dec29.tar.xz.b64.txt",
    "sha256": "b809c57edb3c21aadc821240c81153b229bfd5d4af8331087d7d1b1c47d2caa3",
    "bytes": 14036,
    "blob": "c70b45d6354d905825d16380fe053636b2e6dfde",
    "members": 8,
    "sources": {
      "ActualFA113OriginalPureNumericRosterGate66NonhitDec29.lean": "8066094069d93bab6434db24a59fdc818bbd0407fe9f64e83ee47bf996b05d1f",
      "AuditActualFA113OriginalPureNumericRosterGate66NonhitDec29.lean": "70050a21d93f3594ee59b04b009147be49e91d299c6061efa1a42ec0e769bd76"
    }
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
e=p['gate66_source'];assert e in descriptor['archives']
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
 assert len(rows)==10 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for n,h in p['gate66_raw_pins'].items():assert H(z.extractfile('raw/'+n).read())==h
 print('ORIGINAL_W193_GATE66_RAW_SOURCE_EXACT',len(rows),H(q))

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

r=p['D2_actual_selected17_load_only'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n=r['module'];manifest=z.extractfile(n+'.SHA256SUMS').read()
 rows=manifest.decode().splitlines();assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 msg=z.extractfile(n+'.acceptance.log').read()
 assert b'exact_all_requested_CI; only_original_structure_family; strict_generator; doCheck=true; exact_types; std3; independent_K' in msg
 raw=z.extractfile(n+'.olean').read();assert len(raw)==r['raw_bytes'] and H(raw)==r['raw_sha256']
 pathlib.Path(n+'.olean').write_bytes(raw);pathlib.Path(n+'.SHA256SUMS').write_bytes(manifest);pathlib.Path(n+'.acceptance.log').write_bytes(msg)
 pathlib.Path('D2-actual-selected17-load-only.log').write_text('accepted selected17 load-only '+n+' '+H(raw)+'\n')
 print('ACTUAL_D2_SELECTED17_RESTORE_ONLY',n,len(raw),H(raw))

r=p['FA113_gate66_actual_budget_parent_load_only'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n=r['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 accept=z.extractfile(n+'.acceptance.log').read();assert b'exact_named_types=3; std3; independent_K; no_cut' in accept
 raw=z.extractfile(n+'.olean').read();assert H(raw)==r['raw_sha256'];pathlib.Path(n+'.olean').write_bytes(raw)
 for f in (n+'.SHA256SUMS',n+'.acceptance.log','audit-presentation-only-preflight.json','observed-ring-import-only.json','observed-seqfocus-only.json'):pathlib.Path(f).write_bytes(z.extractfile(f).read())
 pathlib.Path('actual-D2R3-budget-three-load-only.log').write_text('accepted D2R3 budget3 restore-only '+n+' '+H(raw)+'\n')
 print('ACTUAL_D2R3_BUDGET_3_RESTORE_ONLY',n,len(raw),H(raw))
r=p['FA113_gate66_exact_point_new_source'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['blob']
q=base64.b64decode(b''.join(txt.split()),validate=True);assert len(q)==r['bytes'] and H(q)==r['sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('./SHA256SUMS').read().decode().splitlines()
 assert len(rows)==r['members'] and all(H(z.extractfile('./'+f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for f,h in r['sources'].items():
  v=z.extractfile('./'+f).read();assert H(v)==h;pathlib.Path(f).write_bytes(v)
 print('EXACT_FA113_POINT_SOURCE_ONLY_NEW',len(r['sources']),H(q))

PIN_LOAD

mkdir source
tar -xJf exact-W193-source.tar.xz -C source
(cd source && sha256sum -c SHA256SUMS)
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset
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

S=SelectedExactOriginalPureNumericRoster1858ForBudgetDec29
test -s "$S.olean"
test -s D2-actual-selected17-load-only.log
cat D2-actual-selected17-load-only.log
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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log source/exact-original-W193-pure-numeric-roster-structure-metadata.json "$S.SHA256SUMS" "$S.acceptance.log" mathlib-raw-facet-check.log extra-grouped-stock-facets.tsv audit-presentation-only-preflight.json D2-actual-selected17-load-only.log minimal-ring-import-closure-check.log observed-ring-import-only.json observed-seqfocus-only.json ActualOriginalPureNumericRoster1858BudgetNecessaryDec29.SHA256SUMS ActualOriginalPureNumericRoster1858BudgetNecessaryDec29.acceptance.log actual-D2R3-budget-three-load-only.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}

run_stage ActualFA113OriginalPureNumericRosterGate66NonhitDec29 H3-W193-FA113-Actual-Original-PureNumericRoster1858-Gate66-Nonhit-Strict-Type-IndK-Dec29.tar.xz RectangularH3.Backwards107.OriginalFA113PureNumericNonhitDec29.actual_FA113_original_PureNumericRoster1858_gate66_exact_nonhit_dec29 || true
printf 'EXACT_W193_FA113_GATE66_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
