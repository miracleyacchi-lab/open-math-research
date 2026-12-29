#!/usr/bin/env bash
# R2 observed namespace+LCNF-only source correction and four previously unstarted actual consumers; original selected10 and pure8 exact load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-four-roster-native-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-four-native-roster-r2.XXXXXXXX")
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
  "source_sha256": "96b149aa08e1e5ce5a324534afa58bf96811056e6d08e430a65175cb8b917575",
  "source_bytes": 15356,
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
  }
}
SOURCE_PINS
cat > exact-source.tar.xz.b64 <<'SOURCES'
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
SOURCES
base64 -d exact-source.tar.xz.b64 > exact-source.tar.xz
printf '%s  %s\n' '96b149aa08e1e5ce5a324534afa58bf96811056e6d08e430a65175cb8b917575' exact-source.tar.xz|sha256sum -c -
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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log selected-actual-parent-full-member-sha.json mathlib-raw-facet-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}


run_stage ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29 H3-Four-Roster-ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29-Strict-Type-Independent-K-Dec29R2.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.native_literal_fit_iff_common_original_scalar RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_frame_exact_literal_owner_equations_iff_canonical_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_fixed_roster_canonical_ready_iff_finite_y_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_canonical_roster_hit_iff_fully_finite_domain_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_fixed_original_roster_witness_bool_iff_exact_conditions_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_roster_canonical_hit_iff_exists_checked_positive_witness_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_executable_expected_eq_original_selected_native_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_executable_balanced_owner_eq_original_selected_native_dec29 || true
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_mixed_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_mixed_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_one_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_one_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_either_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_either_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
if test -f ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29.actual-K-accepted; then run_stage ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29 H3-Four-Roster-ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_any_original_roster_Hit_iff_canonical_same_owner_vector_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_any_original_roster_Hit_iff_fully_finite_witness_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29;fi
printf 'EXACT_FOUR_ROSTER_NATIVE_R2_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
