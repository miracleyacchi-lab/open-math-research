#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-native-locality-r5'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-native-locality-r5.XXXXXXXX")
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
  "source_sha256": "4900de118baff00e79f04127bf0bccb53ce4820dc48ec36827f58c8abc2e98f7",
  "source_bytes": 3096,
  "pure8_archive_sha256": "5c2d4392b7ec7c8370ed339985e3a3979eed9b97b6ada854ef340ed4afb0849b",
  "pure8_git_commit": "56efcec079b8523f15160d81837084553bd7cc0d",
  "pure8_path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-R2-20261229-H3-Original-Four-Roster-Actual-Eight-Canonical-AllOwner-Finite-Scalar-Equivalences-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt",
  "pure8_raw_sha256": "c0d7cf0326408be8140761d592f1a4778e55328c18c8ebdf1d76b6116c8c06eb",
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
  "selected10_actual_load_only": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162243666744-H3-Exact-Only-Ten-Original-Four-Roster-Native-Data-ConstantInfo-Grafted-Kernel-Generated-Exact-Type-Independent-K-Dec29R1.tar.xz.b64.txt",
    "archive_sha256": "b8148fe5d4c041c1d587cb23c5e1f04898ed831dc5c820f31ecc945547a8ce53",
    "bytes": 20124,
    "raw_sha256": "b90092ef8a469d0a72565f834eb335f2e090f5473045f13c7ff724eabf634430",
    "raw_bytes": 48464,
    "members": 22,
    "git_blob": "53a638b31912aa697b557dda98a5fdf4145688d1"
  },
  "R2_actual_five_load_only": {
    "commit": "464b558150416845f947d5605e1d6da3fcb8cc33",
    "entries": [
      {
        "module": "ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 188352,
        "archive_sha256": "25ee1d49ab75e5c26878953f5c5d852b297d90897084a5edbff858d96be6768b",
        "raw_sha256": "ea85bfa8003ee36bfaf1bc7ac63d5fc3ce443e181ea40d77230d9f4b3040bfc3",
        "raw_bytes": 856240,
        "member_count": 19,
        "type_count": 8,
        "git_blob": "550c95e138c716ee5329ad247250d4f535b6a683"
      },
      {
        "module": "ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 60792,
        "archive_sha256": "48e4fc201d4372a1f0b7033278768ceb83ab1a68f42a45f50784476a4d121b82",
        "raw_sha256": "e32c796758f5a058a3edb0231eb28855674640e20ca58107b48b608899199ee4",
        "raw_bytes": 223600,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "915af910f1435d4907f99f8ef89b1b860d928a38"
      },
      {
        "module": "ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69768,
        "archive_sha256": "1212f7bc3e7a39268d4e80453e26839d93c591dd4857f1147535735de1ba68ca",
        "raw_sha256": "17b1e91dab8a4f1ec0898222d61d9f3e5d08cdae5edee05cd829ab0dc5e97a61",
        "raw_bytes": 259640,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "2fe37081576c343f964e852a6c489a8abe9967d4"
      },
      {
        "module": "ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69556,
        "archive_sha256": "311bbd9196356259944c1f757c15c4884807a2f4aa3b0531b92d29d602346672",
        "raw_sha256": "fda5642b3de1bfc96c1f822c0f3485e6b34fb56f46aaee89f409aa4c4b9a5ffa",
        "raw_bytes": 259752,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "ef15f5f97d2fa26645782d0c435196b13d53a90f"
      },
      {
        "module": "ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69816,
        "archive_sha256": "a7650b8018b6ae4366f9462d30961f8bdd1fd42c78c0fefeb17d228c21f60725",
        "raw_sha256": "dc04f06d3f9baf3a4d5fe16cad39b548de9e5ed3d838e516250f16753820868d",
        "raw_bytes": 259584,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "be8990c04aa16ffb6db06015f993f531c1fb914f"
      }
    ]
  },
  "new_mathlib_extra_source": {
    "path": "Mathlib/Data/Fintype/Pi.lean",
    "sha256": "3621d016ef00906a9538347e3565bc44f5fe22210006ba64009b183c8ff6338f"
  },
  "source_module_sha256": {
    "ActualFA13x13x48Rank113AllFourOriginalNonhitsDec29.lean": "c407217bfcf44fe532836f6a05091758c1a082b44e9822f65d752e130c0edf89",
    "ActualNativeBox193AndBoxExcept199UnifiedFourRosterBoolConsumerDec29.lean": "6324d368eb92ef3a5c0f732d002021f54ce318e9b746a5deb2d28229a33f4729",
    "ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29.lean": "4efbe537043b07e8a8b5c0cda6fa7157edfccd30def058bd192f2cf67534017e",
    "ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29.lean": "875a819f142bf2e070847183e32ae23fb2f1f2d16184b923f8d4eb1ae00ccfb6",
    "AuditActualFA13x13x48Rank113AllFourOriginalNonhitsDec29.lean": "51010ddbea7ddb67a6396c4c1f94e0d5265b26e89a281033d8843b3b9d6fd9c8",
    "AuditActualNativeBox193AndBoxExcept199UnifiedFourRosterBoolConsumerDec29.lean": "f9c78acaef8f9903e80975efba7973c0f95ccf8cf1b6786aab8cdeedd9780e4d",
    "AuditActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29.lean": "4f79377897f9f8c2b8a492ed3700eb37644d00e4888842faf601b5f23227a1be",
    "AuditActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29.lean": "acca456840d832205c1a536e2819a4ef745ec52c18e9f1db388e554186be682c"
  },
  "source": {
    "module": "ActualOriginalNativeRosterReadyEqualsTwoOwnerCycleEdgesDec29",
    "old_source_sha256": "12bea90418dc40043737164eb303098af554052b61e4db16234745724e27bdef",
    "source_members": {
      "ActualOriginalNativeRosterReadyEqualsTwoOwnerCycleEdgesDec29.lean": "4ab1769106bb490cfd3c2d17c7283d895cfa4d255ca8fec3fb1691b9ccccc65f",
      "AuditActualOriginalNativeRosterReadyEqualsTwoOwnerCycleEdgesDec29.lean": "5ab77084286c886add8d610f5977e253e287a516b35fc5191547688578b62377",
      "FixtureActualNativeLocalityComputableDecideDec29R5.lean": "143f54b857f9c7f832d76cd80ce84608d882f7439bf7557a43371af63be24dbf",
      "R4-to-R5-observed-only.diff": "57548fce3cea85d7d188aadc931433836e1a2765f757b1be0858ed795a76a7e1"
    },
    "observed_actual_failed_job": 162306907808,
    "fixture_expected": "false"
  },
  "R3_actual_two_load_only": {
    "commit": "4037010324268525493d9feec7282c7df60ea94f",
    "entries": [
      {
        "module": "ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162297663620-H3-Four-Roster-ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29-Strict-Type-Independent-K-Dec29R3.tar.xz.b64.txt",
        "bytes": 54412,
        "archive_sha256": "de163289d755585549014b498054f597f015b1d6d536f14ddfee7529d9e9270c",
        "git_blob": "b0c2db4c7b0c5eb1f80682e3ac541a8875a84e77",
        "raw_bytes": 184480,
        "raw_sha256": "9c6c7f2245383c13182e34777069d313aa4f86ee9f2e193fa4bff005784bb5de",
        "member_count": 21,
        "type_count": 3
      },
      {
        "module": "ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162297663620-H3-Four-Roster-ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29-Strict-Type-Independent-K-Dec29R3.tar.xz.b64.txt",
        "bytes": 54756,
        "archive_sha256": "bcf51200727032910f3e3a4e5434ef91bae33e1d45f4156e51d24ecd4d2c2533",
        "git_blob": "e7bf2d12d72b6fd04be561c0f52d8675556630b1",
        "raw_bytes": 184736,
        "raw_sha256": "64790e514d49ccfdeaa9e109106317e84fed405b7e8a6ec8cbb9167dc364025c",
        "member_count": 21,
        "type_count": 5
      }
    ]
  },
  "pure_DP6_actual_load_only": {
    "commit": "7461c82320fc094b913d7628fe16b73be7bdd6eb",
    "entries": [
      {
        "module": "H3OriginalFiniteRosterExactCyclicPathDPDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-DP-20261229-H3-Original-Finite-Roster-Exact-Cyclic-Path-DP-Actual-Pure4-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
        "bytes": 55072,
        "archive_sha256": "63c919f930920f4cf76c1eefc603fdd829f32439239fe70efa8473f4ed0d9d0c",
        "git_blob": "57d5a6e91345ce4e8527daaae250207fc1065e84",
        "raw_bytes": 203280,
        "raw_sha256": "b3bafe2886479b77f334b4ccbd269094ee3da8489217ef808f99835a0197b923",
        "member_count": 15,
        "sums": "PURE4-SHA256SUMS",
        "acceptance": "PURE4-ACCEPTANCE.txt",
        "type_count": 4,
        "K_log": "H3OriginalFiniteRosterExactCyclicPathDPDec29.K-path-repair.log"
      },
      {
        "module": "H3OriginalFiniteRosterExactIndexedCycleVectorsDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-DP-20261229-H3-Original-Finite-Roster-Exact-Indexed-Cycle-Vector-Actual-Pure2-Own-Succ-Proof-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
        "bytes": 57296,
        "archive_sha256": "1eeac3a59e90322bfd725b18ec03e96f175b5413ae35da8fb8b5a831ddbb0d35",
        "git_blob": "6a89a34f64f74cd179b27b405c127de3eb7837b2",
        "raw_bytes": 198576,
        "raw_sha256": "5fc6046bfd7a653d57ccffe409d0e5118689d3561197538d512b5ab81e8ede67",
        "member_count": 15,
        "sums": "INDEXED2-ACTUAL-SHA256SUMS",
        "acceptance": "INDEXED2-ACTUAL-ACCEPTANCE.txt",
        "type_count": 2,
        "K_log": "H3OriginalFiniteRosterExactIndexedCycleVectorsDec29.K.log"
      }
    ]
  }
}
SOURCE_PINS
cat > exact-source.tar.xz.b64 <<'SOURCES'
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
SOURCES
base64 -d exact-source.tar.xz.b64 > exact-source.tar.xz
printf '%s  %s\n' '4900de118baff00e79f04127bf0bccb53ce4820dc48ec36827f58c8abc2e98f7' exact-source.tar.xz|sha256sum -c -
mkdir source
tar -xJf exact-source.tar.xz -C source
(cd source && sha256sum -c SHA256SUMS)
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
r=p['selected10_actual_load_only'];q=base64.b64decode(b''.join(get(os.environ['CAPSULE_COMMIT'],r['path']).split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n='ExactSelectedOriginalFourRosterDataDec29';rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==21 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 assert 'ten_only_no_old_geometry; strict_generator; doCheck=true; exact_types; std3; independent_K' in z.extractfile(n+'.acceptance.log').read().decode()
 b=z.extractfile(n+'.olean').read();assert len(b)==r['raw_bytes'] and H(b)==r['raw_sha256'];pathlib.Path(n+'.olean').write_bytes(b)
 members={f:z.extractfile(f).read() for h,f in [row.split('  ',1)for row in rows]}
 pathlib.Path('selected-actual-parent-full-member-sha.json').write_text(json.dumps({f:H(data) for f,data in members.items()},indent=2)+'\n')
 print('ACCEPTED_ORIGINAL_SELECTED_TEN_LOAD_ONLY',n,len(b),H(b))
q=base64.b64decode(b''.join(get(p['pure8_git_commit'],p['pure8_path']).split()),validate=True);assert H(q)==p['pure8_archive_sha256'] and len(q)==154572
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines();assert len(rows)==20
 assert all(H(z.extractfile(n).read())==h for h,n in [row.split('  ',1)for row in rows])
 n='H3OriginalRosterExactCanonicalAllOwnerWitnessEliminationDec29.olean';b=z.extractfile(n).read();assert H(b)==p['pure8_raw_sha256'];pathlib.Path(n).write_bytes(b);print('ACCEPTED_PURE8_LOAD_ONLY',n,len(b),H(b))
r=p['standard_table_exact_archive'];q=base64.b64decode(b''.join(get(r['commit'],p['retpath']+r['file']).split()),validate=True);assert H(q)==r['sha']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile(r['sums']).read().decode().splitlines();assert len(rows)==r['members']
 assert all(H(z.extractfile(n).read())==h for h,n in [row.split('  ',1)for row in rows])
 assert r['marker'] in z.extractfile(r['accept']).read().decode()
 n='complete-2601-proof-facets-pins.tsv';b=z.extractfile(n).read();assert H(b)==r['raw'][n];pathlib.Path(n).write_bytes(b);print('ORIGINAL_STANDARD_ONLY_FIXED_TABLE',H(b))
r=p['R2_actual_five_load_only']; rec=[]
for e in r['entries']:
 txt=get(r['commit'],e['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==e['git_blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True)
 assert len(q)==e['bytes'] and H(q)==e['archive_sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=e['module']; rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==e['member_count'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  sig=z.extractfile(n+'.acceptance.log').read().decode();assert 'std3; independent_K; no_cut' in sig
  ty=json.loads(z.extractfile(n+'.type-axioms.json').read())['verified_named_std3']
  assert len(ty)==e['type_count'] and all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in ty)
  b=z.extractfile(n+'.olean').read();assert len(b)==e['raw_bytes'] and H(b)==e['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(b);print('ACTUAL_R2_RESTORE_ONLY',n,len(b),H(b))
  rec.append(dict(module=n,member_sha_count=len(rows),raw_sha256=H(b),archive_sha256=H(q),type_count=len(ty)))
pathlib.Path('R2-actual-five-load-only-full-member-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')


r=p['R3_actual_two_load_only'];rec=[]
for e in r['entries']:
 txt=get(r['commit'],e['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==e['git_blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True)
 assert len(q)==e['bytes'] and H(q)==e['archive_sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=e['module'];rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==e['member_count'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  sig=z.extractfile(n+'.acceptance.log').read().decode();assert 'std3; independent_K; no_cut' in sig
  ty=json.loads(z.extractfile(n+'.type-axioms.json').read())['verified_named_std3']
  assert len(ty)==e['type_count'] and all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in ty)
  b=z.extractfile(n+'.olean').read();assert len(b)==e['raw_bytes'] and H(b)==e['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(b);print('ACTUAL_R3_RESTORE_ONLY',n,len(b),H(b))
  rec.append(dict(module=n,member_count=len(rows),raw_sha256=H(b),archive_sha256=H(q),type_count=len(ty)))
r=p['pure_DP6_actual_load_only']
for e in r['entries']:
 txt=get(r['commit'],e['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==e['git_blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True)
 assert len(q)==e['bytes'] and H(q)==e['archive_sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=e['module'];rows=z.extractfile(e['sums']).read().decode().splitlines()
  assert len(rows)==e['member_count'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  ty=z.extractfile(n+'.type.log').read().decode()
  ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",ty,re.M)
  assert len(ax)==e['type_count'] and all(not(set(s0.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,s0 in ax)
  assert z.extractfile(e['K_log']).read().decode().strip()=='replaying '+n
  b=z.extractfile(n+'.olean').read();assert len(b)==e['raw_bytes'] and H(b)==e['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(b);print('ACTUAL_PURE_DP6_RESTORE_ONLY',n,len(b),H(b))
  rec.append(dict(module=n,member_count=len(rows),raw_sha256=H(b),archive_sha256=H(q),type_count=len(ax)))
pathlib.Path('R3-and-DP6-actual-load-only-full-member-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')

PIN_LOAD
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring Mathlib.Data.Fintype.Pi
 printf '%s  %s\n' 3621d016ef00906a9538347e3565bc44f5fe22210006ba64009b183c8ff6338f Mathlib/Data/Fintype/Pi.lean|sha256sum -c -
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
oldnames={x.split('\t')[2] for x in rows}; newer={}
for q in paths:
 if not q.is_dir() or q==pathlib.Path(os.getcwd()) or 'lean-4.33.1-linux/lib/lean' in str(q):continue
 for file in q.rglob('*.olean*'):
  if not file.is_file() or file.name.endswith('.hash'):continue
  n=str(file.relative_to(q))
  if n in oldnames or n in newer:continue
  newer[n]=(hashlib.file_digest(file.open('rb'),'sha256').hexdigest(),file.stat().st_size)
assert 'Mathlib/Data/Fintype/Pi.olean' in newer
pathlib.Path('extra-Mathlib-Pi-proof-facet-pins.tsv').write_text(''.join(f'{h}\t{b}\t{n}\n' for n,(h,b) in sorted(newer.items())))
print('extra exact pinned Mathlib Pi proof facets',len(newer))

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




cp source/*.lean .
run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi

 if ! /usr/bin/time -f 'executable_fixture_s=%e peak_rss_kib=%M exit=%x' -o "$T.fixture.metrics" timeout 60 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false FixtureActualNativeLocalityComputableDecideDec29R5.lean > "$T.fixture.log" 2>&1;then tail -40 "$T.fixture.log";echo "EXECUTABLE_EDGE_FIXTURE_FAILED $T";return 1;fi
 grep -Fx 'false' "$T.fixture.log" || return 1
 cat "$T.fixture.metrics"
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut; executable_fixture_false\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log selected-actual-parent-full-member-sha.json mathlib-raw-facet-check.log R2-actual-five-load-only-full-member-receipt.json R3-and-DP6-actual-load-only-full-member-receipt.json extra-Mathlib-Pi-proof-facet-pins.tsv "$T.fixture.metrics" "$T.fixture.log" FixtureActualNativeLocalityComputableDecideDec29R5.lean source/R4-to-R5-observed-only.diff)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}


run_stage ActualOriginalNativeRosterReadyEqualsTwoOwnerCycleEdgesDec29 H3-Native-Locality-R5-ActualTwoOwnerCycleEdges-Strict-Type-ComputableFixture-IndK-Dec29.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_native_ready_iff_all_local_rows_at_original_owner_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_native_local_rows_depend_on_two_original_owner_values_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.pairCharge_matches_both_actual_original_vector_values_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_native_ready_iff_every_original_two_owner_edge_bool_dec29 || true
printf 'EXACT_NATIVE_LOCALITY_R5_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
