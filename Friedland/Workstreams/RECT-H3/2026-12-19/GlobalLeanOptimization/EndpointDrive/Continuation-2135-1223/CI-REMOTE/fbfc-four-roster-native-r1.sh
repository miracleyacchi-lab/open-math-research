#!/usr/bin/env bash
# Original four exact Roster native data and five new source units; no old57/440/pure8 replay.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-four-roster-native-r1'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-four-native-roster.XXXXXXXX")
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

cat > requested-source-pins.json <<'SOURCE_PINS'
{
  "parts": [
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/roster4-dec29-originals.part000.b64.txt",
      "sha256": "20c3bcc389eb9a8fd89efbacd1161ddc38445884854bbf0136216df2eb60ae7c",
      "bytes": 600000,
      "base64_text_sha256": "bbbd9df1ad7e4e0e9f7a103e296554589fd73f6e0b41d2f302537471046b67b0",
      "git_blob_sha": "579f88d41beefa2fecda5779dc0a5a63dbd4b84e"
    },
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/roster4-dec29-originals.part001.b64.txt",
      "sha256": "c6021ebb16c2b8555426a49ed18a53ed909aa301bd2322425df0b6f1e3de4729",
      "bytes": 410876,
      "base64_text_sha256": "8ca1cf0e33a6565cbe6990d68b7460a68fa63a4fd38251dcd681a7e41dd7c8bc",
      "git_blob_sha": "374aee0213d42cc77bd84690a0f92abab39b48fd"
    }
  ],
  "raw_sha256": "b5fbe8329aed77225b64dba71e1baf9eb86c680e4b74af94f64e1dae9d1fe8de",
  "raw_bytes": 1010876,
  "source_sha256": "5b39257b169d3d796a55acce32324385319ec22ba49140ccd565e41c2c67c496",
  "source_bytes": 14656,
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
  "retpath": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/"
}
SOURCE_PINS
cat > exact-source.tar.xz.b64 <<'SOURCES'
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
SOURCES
base64 -d exact-source.tar.xz.b64 > exact-source.tar.xz
printf '%s  %s\n' '5b39257b169d3d796a55acce32324385319ec22ba49140ccd565e41c2c67c496' exact-source.tar.xz|sha256sum -c -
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
parts=[]
for row in p['parts']:
 s=get(os.environ['CAPSULE_COMMIT'],row['path']);assert H(s)==row['base64_text_sha256']
 b=base64.b64decode(b''.join(s.split()),validate=True);assert len(b)==row['bytes'] and H(b)==row['sha256'];parts.append(b)
q=b''.join(parts);assert len(q)==p['raw_bytes'] and H(q)==p['raw_sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 r=json.loads(z.extractfile('raw-providers-pinned.json').read());assert r==json.load(open('source/raw-providers-pinned.json'))
 pathlib.Path('raw').mkdir()
 for k in r:
  n='raw/'+k['module']+'.olean';b=z.extractfile(n).read();assert len(b)==k['bytes'] and H(b)==k['sha256'];pathlib.Path(n).write_bytes(b)
  print('ORIGINAL_RAW_ONLY',n,len(b),H(b))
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
PIN_LOAD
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



cp source/*.lean .
cp source/requested-exact-selected-four-Hit-names.txt source/base-fixed-actual-stock-imports.txt .
printf '%s\n' "$PWD"/raw/*.olean > raw-exact-absolute-paths.txt
S=ExactSelectedOriginalFourRosterDataDec29
G=ReplayOnlyExactOriginalFourRosterDataDec29
/usr/bin/time -f 'generator_strict_and_doCheck_s=%e peak_rss_kib=%M exit=%x' -o "$S.selector.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$G.lean" base-fixed-actual-stock-imports.txt raw-exact-absolute-paths.txt requested-exact-selected-four-Hit-names.txt "$S.olean" > "$S.selector.log" 2>&1 || { tail -80 "$S.selector.log"; echo NEW_SELECTED_DATA_KERNEL_FAILED; exit 1; }
python3 - <<'CI'
import pathlib,re
s=pathlib.Path('ExactSelectedOriginalFourRosterDataDec29.selector.log').read_text()
assert 'error:' not in s and 'warning:' not in s and 'sorryAx' not in s
targets=set(pathlib.Path('requested-exact-selected-four-Hit-names.txt').read_text().split())
selected=set(re.findall(r'^ACTUAL_DO_CHECK_ORIGINAL (\S+) ',s,re.M));expected=targets|{n+'._proof_1' for n in targets if 'Backwards107.' in n};assert selected==expected,(selected,expected)
actual=set(re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',s,re.M));assert actual==targets
print('actual original reached strict/doCheck exact',len(selected),len(targets))
CI
cat > AuditExactSelectedOriginalFourRosterDataDec29.lean <<'EXACT_TYPES'
import ExactSelectedOriginalFourRosterDataDec29
#check (RectangularH3.expected : Nat→Nat→Nat→Nat)
#check (RectangularH3.EarlyTransport46.balancedOwner100 : (a R:Nat)→Fin a→Nat)
#check (RectangularH3.Backwards107.mixedCollisionShortHit1225 : Nat→Nat→Nat→Prop)
#check (RectangularH3.Backwards107.rosterOneMarkedHit0031 : Nat→Nat→Nat→Prop)
#check (RectangularH3.Backwards107.rosterEitherMarkedHit1007 : Nat→Nat→Nat→Prop)
#check (RectangularH3.Backwards107.rosterAnyMarkLongHit1019 : Nat→Nat→Nat→Prop)
#print axioms RectangularH3.expected
#print axioms RectangularH3.EarlyTransport46.balancedOwner100
#print axioms RectangularH3.Backwards107.mixedCollisionShortHit1225
#print axioms RectangularH3.Backwards107.rosterOneMarkedHit0031
#print axioms RectangularH3.Backwards107.rosterEitherMarkedHit1007
#print axioms RectangularH3.Backwards107.rosterAnyMarkLongHit1019
EXACT_TYPES
/usr/bin/time -f 'selected_type_s=%e peak_rss_kib=%M exit=%x' -o "$S.type.metrics" timeout 100 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$S.lean" > "$S.type-axioms.log" 2>&1 || { tail -80 "$S.type-axioms.log"; echo NEW_SELECTOR_TYPE_FAILED; exit 1; }
mapfile -t targets < requested-exact-selected-four-Hit-names.txt
python3 audit-standard-named.py "$S.type-axioms.log" "${targets[@]}"
/usr/bin/time -f 'selected_independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$S.kernel.metrics" timeout 100 leanchecker -v "$S" > "$S.kernel.log" 2>&1 || { tail -80 "$S.kernel.log"; echo NEW_SELECTOR_K_FAILED; exit 1; }
grep -Fx "replaying $S" "$S.kernel.log"
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$S.selector.log" "$S.type-axioms.log" "$S.kernel.log";then exit 1;fi
cat "$S.selector.metrics" "$S.type.metrics" "$S.kernel.metrics"
printf 'FOUR_ORIGINAL_NATIVE_DATA_SELECTED_KERNEL_GENERATED; exact_six_target_full_CI; ten_only_no_old_geometry; strict_generator; doCheck=true; exact_types; std3; independent_K; no_cut\n'|tee "$S.acceptance.log"
files=("$G.lean" "$S.olean" "Audit$S.lean" "$S.selector.log" "$S.type-axioms.log" "$S.type-axioms.json" "$S.kernel.log" "$S.selector.metrics" "$S.type.metrics" "$S.kernel.metrics" "$S.acceptance.log" requested-source-pins.json source/raw-providers-pinned.json requested-exact-selected-four-Hit-names.txt base-fixed-actual-stock-imports.txt fixed-pins.log lean.version runtime-check.log standard-check.log original-four-and-pure8-immutable-parent-check.log mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > "$S.SHA256SUMS";sha256sum -c "$S.SHA256SUMS"
A=H3-Exact-Only-Ten-Original-Four-Roster-Native-Data-ConstantInfo-Grafted-Kernel-Generated-Exact-Type-Independent-K-Dec29R1.tar.xz
tar -cJf "$A" -- "${files[@]}" "$S.SHA256SUMS";emit_verified_return "$A" "$A";touch "$S.actual-K-accepted"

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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log source/raw-providers-pinned.json mathlib-raw-facet-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}

run_stage ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29 H3-Four-Roster-ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29-Strict-Type-Independent-K-Dec29R1.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.native_literal_fit_iff_common_original_scalar RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_frame_exact_literal_owner_equations_iff_canonical_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_fixed_roster_canonical_ready_iff_finite_y_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_canonical_roster_hit_iff_fully_finite_domain_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_fixed_original_roster_witness_bool_iff_exact_conditions_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_roster_canonical_hit_iff_exists_checked_positive_witness_dec29 || true
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R1.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_mixed_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_mixed_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R1.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_one_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_one_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R1.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_either_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_either_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R1.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_any_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_any_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
printf 'EXACT_FOUR_ROSTER_NATIVE_R1_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
