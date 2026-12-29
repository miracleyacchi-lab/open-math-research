#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-w193-dominance-d1'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-w193-dominance-d1.XXXXXXXX")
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
  "new_W193_source": {
    "commit": "fb87f4244c4b18aeefe19a8afb40c08b412f50bf",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Inputs/H3-Original-W193-PaddedMixedLong-And-RosterMixedLong-Exact-AnyMark-Original-Box-Consumer-Source-Only-Dec29.tar.xz.b64.txt",
    "bytes": 19572,
    "archive_sha256": "4c7fc1733ea9ce860fa27d693d57b441de5c9f817aa01b878cc470598358671f",
    "git_blob": "5d6a441e7246426188f445ca398a3f51bdf02c6d",
    "original_raw_pins": {
      "PaddedMixedLongHit2135.olean": "4fd961fa2dbaf5a4940d90b01c02e4760dbdc7bba3834e777d8fd810f0258205",
      "RosterMixedLongHit2227.olean": "e999cc823c7337d9d841acd7c7230aabb9ec2739c2e6874360cc24881ac59d58"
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

r=p['new_W193_source'];txt=get(r['commit'],r['path'])
assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==r['git_blob']
q=base64.b64decode(b''.join(txt.split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['archive_sha256']
pathlib.Path('exact-W193-source.tar.xz').write_bytes(q)
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines()
 assert len(rows)==10 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 for n,h in r['original_raw_pins'].items():assert H(z.extractfile('raw/'+n).read())==h
 print('ORIGINAL_W193_TWO_RAW_SOURCE_EXACT',len(rows),H(q))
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
cp source/requested-exact-additional-original-PaddedAndMixedLong-Hit-names.txt source/base-original-accepted-selected-load-only.txt .
printf '%s\n' "$PWD"/source/raw/*.olean > raw-exact-absolute-paths.txt
S=ExactSelectedAdditionalOriginalTwoRosterW193DataDec29
G=ReplayOnlyExactAdditionalOriginalTwoRosterW193DataDec29
/usr/bin/time -f 'generator_strict_and_doCheck_s=%e peak_rss_kib=%M exit=%x' -o "$S.selector.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$G.lean" base-original-accepted-selected-load-only.txt raw-exact-absolute-paths.txt requested-exact-additional-original-PaddedAndMixedLong-Hit-names.txt "$S.olean" > "$S.selector.log" 2>&1 || { tail -80 "$S.selector.log"; echo NEW_SELECTED_DATA_KERNEL_FAILED; exit 1; }
python3 - <<'CI'
import pathlib,re
s=pathlib.Path('ExactSelectedAdditionalOriginalTwoRosterW193DataDec29.selector.log').read_text()
assert 'error:' not in s and 'warning:' not in s and 'sorryAx' not in s
targets=set(pathlib.Path('requested-exact-additional-original-PaddedAndMixedLong-Hit-names.txt').read_text().split())
selected=set(re.findall(r'^ACTUAL_DO_CHECK_ORIGINAL (\S+) ',s,re.M));expected=targets|{n+'._proof_1' for n in targets if 'Backwards107.' in n};assert selected==expected,(selected,expected)
actual=set(re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',s,re.M));assert actual==targets
print('actual original reached strict/doCheck exact',len(selected),len(targets))
CI
cat > AuditExactSelectedAdditionalOriginalTwoRosterW193DataDec29.lean <<'EXACT_TYPES'
import ExactSelectedAdditionalOriginalTwoRosterW193DataDec29
#check (RectangularH3.Backwards107.paddedMixedLongHit2135 : Nat→Nat→Nat→Prop)
#check (RectangularH3.Backwards107.rosterMixedLongHit2227 : Nat→Nat→Nat→Prop)
#print axioms RectangularH3.Backwards107.paddedMixedLongHit2135
#print axioms RectangularH3.Backwards107.rosterMixedLongHit2227
EXACT_TYPES
/usr/bin/time -f 'selected_type_s=%e peak_rss_kib=%M exit=%x' -o "$S.type.metrics" timeout 100 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$S.lean" > "$S.type-axioms.log" 2>&1 || { tail -80 "$S.type-axioms.log"; echo NEW_SELECTOR_TYPE_FAILED; exit 1; }
mapfile -t targets < requested-exact-additional-original-PaddedAndMixedLong-Hit-names.txt
python3 audit-standard-named.py "$S.type-axioms.log" "${targets[@]}"
/usr/bin/time -f 'selected_independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$S.kernel.metrics" timeout 100 leanchecker -v "$S" > "$S.kernel.log" 2>&1 || { tail -80 "$S.kernel.log"; echo NEW_SELECTOR_K_FAILED; exit 1; }
grep -Fx "replaying $S" "$S.kernel.log"
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$S.selector.log" "$S.type-axioms.log" "$S.kernel.log";then exit 1;fi
cat "$S.selector.metrics" "$S.type.metrics" "$S.kernel.metrics"
printf 'EXACT_ORIGINAL_W193_TWO_NATIVE_DATA_SELECTED_KERNEL_GENERATED; exact_two_target_full_CI; four_new_only; strict_generator; doCheck=true; exact_types; std3; independent_K; no_cut\n'|tee "$S.acceptance.log"
files=("$G.lean" "$S.olean" "Audit$S.lean" "$S.selector.log" "$S.type-axioms.log" "$S.type-axioms.json" "$S.kernel.log" "$S.selector.metrics" "$S.type.metrics" "$S.kernel.metrics" "$S.acceptance.log" requested-source-pins.json source/exact-original-two-W193-and-existing-any-raw-metadata.json requested-exact-additional-original-PaddedAndMixedLong-Hit-names.txt base-original-accepted-selected-load-only.txt fixed-pins.log lean.version runtime-check.log standard-check.log original-four-and-pure8-immutable-parent-check.log mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > "$S.SHA256SUMS";sha256sum -c "$S.SHA256SUMS"
A=H3-W193-Exact-Only-Two-Additional-Original-Mixed-Rosters-Kernel-Generated-ExactType-IndK-Dec29D1.tar.xz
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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log source/exact-original-two-W193-and-existing-any-raw-metadata.json "$S.SHA256SUMS" "$S.acceptance.log" mathlib-raw-facet-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}

run_stage ActualOriginalTwoAdditionalW193RostersImplyOriginalAnyMarkDec29 H3-W193-Actual-Dominance-Padded-And-Mixed-Long-Original-AnyMark-Strict-Type-IndK-Dec29D1.tar.xz RectangularH3.Backwards107.OriginalW193RosterDominanceDec29.padded_mixed_long_actual_original_implies_roster_mixed_long_dec29 RectangularH3.Backwards107.OriginalW193RosterDominanceDec29.roster_mixed_long_actual_original_implies_any_mark_long_dec29 RectangularH3.Backwards107.OriginalW193RosterDominanceDec29.original_box_any_mark_nonhit_consumes_both_actual_W193_mixed_long_gates_dec29 || true
printf 'EXACT_W193_D1_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
