#!/usr/bin/env bash
# This hook MUST run after real Eighth strict, exact types/std3 and independent
# K have succeeded on the exact actual current native root. No setup/root
# restore is repeated. No Git writes or submissions. It never changes objects/.
set -euo pipefail
umask 077
: "${H3_ACTUAL_NATIVE_OBJECTS:?}" "${H3_ACTUAL_EIGHTH_ROOT_RAW_SHA:?}" "${STANDARD_LP:?}" "${LEAN_FIXED_BIN:?}" "${RUNNER_TEMP:?}"
[[ "$H3_ACTUAL_EIGHTH_ROOT_RAW_SHA" =~ ^[0-9a-f]{64}$ ]]
objs=$(realpath "$H3_ACTUAL_NATIVE_OBJECTS")
[[ -d "$objs" ]]
eighth=NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28
p=${H3_ACTUAL_EIGHTH_ROOT_RAW_PATH:-"$objs/$eighth.olean"}
[[ "$(basename "$p")" == "$eighth.olean" && -s "$p" ]]
printf '%s  %s\n' "$H3_ACTUAL_EIGHTH_ROOT_RAW_SHA" "$p"|sha256sum -c -
p=$(realpath "$p");ep=$(dirname "$p")
B=$(realpath "$LEAN_FIXED_BIN")
if [[ -f "$B" ]];then B=$(dirname "$B");fi
[[ -x "$B/lean" && -x "$B/leanchecker" ]]
"$B/lean" --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
W=$(mktemp -d "$RUNNER_TEMP/h3-u3-accepted-proof-attach-to-verified-eighth.XXXXXXXX")
mkdir -p "$W/src/donors" "$W/new"
cd "$W"
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
# Fixed original donors are for readModuleData only. They are NEVER on
# LEAN_PATH. All mathlib/runtime and official physical objects are reused
# exactly as already pinned and verified by the immediately preceding run.
python3 - "$W" <<'FETCH'
import hashlib,json,pathlib,base64,subprocess,tarfile,re,sys,io
w=pathlib.Path(sys.argv[1]);src=w/'src';H=lambda b:hashlib.sha256(b).hexdigest()
def get(c,p):
 assert re.fullmatch(r'[0-9a-f]{40}',c) and not p.startswith('/') and '..' not in pathlib.PurePosixPath(p).parts
 assert re.fullmatch(r'[A-Za-z0-9_./-]+',p),p
 return subprocess.check_output(['curl','--proto','=https','--tlsv1.2','-fsSL','--retry','2','--max-time','160',f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{c}/{p}'])
def decode(b):return base64.b64decode(b''.join(b.split()),validate=True)
def unpack(b):
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  fs={}
  for m in t.getmembers():
   n=pathlib.PurePosixPath(m.name);assert m.isfile() and not n.is_absolute() and '..' not in n.parts and m.name not in fs,m.name
   fs[m.name]=t.extractfile(m).read()
  sums={n:h for h,n in (row.split('  ',1) for row in fs['SHA256SUMS'].decode().splitlines())}
  assert set(sums)==set(fs)-{'SHA256SUMS'}
  for n,h in sums.items():assert H(fs[n])==h,n
  return fs
b=decode(get('7703b0e1982da9f746a2a029fc5d59f9fa113bc3','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-High423-After-Actual-Eighth-Dec28/H3-Source-Only-After-Actually-Accepted-Eighth-Exact-Current-Six-High423-With-Preserved-Old-Guards-And-Attach-Only-Previously-Accepted-Proof-Terms-Dec28.tar.xz.b64'))
assert len(b)==12464 and H(b)=='ea648e4503d49774fe6fb5890d74fc25b86da932dd181beee78c30c5282e99a6'
cap=unpack(b);assert len(cap)-1==8
for n,b in cap.items():(src/n).write_bytes(b)
# The previously accepted actual high proof/selected raw together.
bb=b''
for c,p,n,h in [
 ('75b4dd6a126acac728e552a8386848ef26f561a5','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part000.b64.txt',600000,'a83594b0bb47f44fd124b1923705fb1ced1b5a4988ad653f1e84313633afc3fb'),
 ('9674d7819058404c6badaccbb99de29cf47ea446','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part001.b64.txt',600000,'38721892cd7ba151f212a5f7f64f1a295f5cf5bac9284dfb3278e045b76e1cb2'),
 ('36826d77aede27942dc1dd4a7bed81500a5ff4f5','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part002.b64.txt',85432,'072f8984b8e4a1ccbf4428eb4450b41212ae3617ff090a8f394d2b22e7344489')]:
 b=decode(get(c,p));assert len(b)==n and H(b)==h,p;bb+=b
assert len(bb)==1285432 and H(bb)=='a695611492ae58b2ccb8844d3dbeb0df7a0fd516008c957b570620debd2ba36f'
fs=unpack(bb);assert len(fs)-1==27
pins=json.loads(cap['OFFICIAL-EXACT-PARENT-AND-DONOR-PINS.json'])
high=pins['new_exact_accepted_donors']['AcceptedHighBridgeR4']
old=pins['existing_old_comparison_donors_only']['already_checked_selected_193']
for p in [high,old]:
 n=p['module']+'.olean';b=fs[n];assert H(b)==p['sha256'] and len(b)==p['bytes'];(src/'donors'/n).write_bytes(b)
# Retrieve just comparison originals from the prior exact published capsule.
i=get('216bdf848fbd977dd98acc1b9e8f2bfe1ba1880a','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-Selected-High423-Exact-Slim134-Dec28/exact-donor-and-standard-pinned-index.json')
assert H(i)=='47712c1bd1fd0ebf28309bbc29b0f3b15b0801e8f9bb52ed4e362ad1a9133118'
idx=json.loads(i);bb=b''
for j,p in enumerate(idx['pack']['parts']):
 assert p['i']==j;b=decode(get(p['commit'],p['path']));assert len(b)==p['n'] and H(b)==p['sha256'];bb+=b
assert len(bb)==idx['pack']['bytes'] and H(bb)==idx['pack']['sha256']
small=unpack(bb)
for n,p in pins['existing_old_comparison_donors_only']['exact_old_14_slim_raw'].items():
 b=small[n];assert H(b)==p['raw_SHA256'] and len(b)==p['bytes'];(src/'donors'/pathlib.PurePosixPath(n).name).write_bytes(b)
core=pins['new_exact_accepted_donors']['AcceptedCore2'];n=core['module']+'.olean';b=small['raw/base/'+n]
assert H(b)==core['sha256'] and len(b)==core['bytes'];(src/'donors'/n).write_bytes(b)
assert len(list((src/'donors').glob('*.olean')))==17
print('ACTUAL_NATIVE_EIGHTH_PARENT_REUSED_ACCEPTED_HIGH423_AND_CORE_ONLY_OLD_COMPARISON_15',flush=True)
FETCH
export LEAN_PATH="$W/new:$ep:$objs:$STANDARD_LP"
export LEAN_KERNEL_PATH="$LEAN_PATH" H3_VERIFIED_REAL_PROVIDERS="$LEAN_PATH" LEAN_NUM_THREADS=1
cd "$W/src"
gen=KernelAttachAcceptedHigh423TermsOnlyToTheExactNativeEighthDec28
att=AcceptedHigh423OriginalProofTermsAttachedToTheExactNativeEighthDec28
m=NativeSixAfterTrueEighthWithExactlyOriginalHighSecondAllPivotGuardsAndTheActuallyCheckedFiniteDefect423Dec28
a=AuditNativeSixAfterTrueEighthWithExactlyOriginalHighSecondAllPivotGuardsAndTheActuallyCheckedFiniteDefect423Dec28
if ! /usr/bin/time -v timeout 300 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$gen.lean" > "$W/new/ATTACH-GENERATOR-STRICT.log" 2>&1;then tail -100 "$W/new/ATTACH-GENERATOR-STRICT.log";exit 81;fi
if ! /usr/bin/time -v timeout 600 "$B/lean" -j1 -M3350 --run "$gen.lean" parent-imports.txt providers.tsv requested-accepted-exact-proof-roots.txt base-original-names.txt "$att" "$W/new/$att.olean" > "$W/new/ATTACH-EXACT-ACCEPTED-PROOF-KERNEL.log" 2>&1;then tail -120 "$W/new/ATTACH-EXACT-ACCEPTED-PROOF-KERNEL.log";exit 82;fi
grep -F 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ' "$W/new/ATTACH-EXACT-ACCEPTED-PROOF-KERNEL.log"
# End result selected names must come ONLY from accepted high proof or
# accepted pure core raw. No old original declarations re-checked/replayed.
awk -F'\t' 'NF>1 && $1!="AcceptedHighBridgeR4" && $1!="AcceptedCore2"{bad=1} END{exit bad}' "$W/new/$att.olean.selected.tsv"
if ! /usr/bin/time -v timeout 600 "$B/leanchecker" -v "$att" > "$W/new/ATTACH-INDEPENDENT-K.log" 2>&1;then tail -100 "$W/new/ATTACH-INDEPENDENT-K.log";exit 83;fi
grep -F "replaying $att" "$W/new/ATTACH-INDEPENDENT-K.log"
cp "$gen.lean" "$m.lean" "$a.lean" OFFICIAL-EXACT-PARENT-AND-DONOR-PINS.json "$W/new/"
cd "$W/new"
printf '%s  %s\n' "$H3_ACTUAL_EIGHTH_ROOT_RAW_SHA" "$eighth.olean" > EXACT-ACTUAL-EIGHTH-PARENT-SHA256.txt
cat > AuditAttachedExactHigh423TheoremDec28.lean <<'LEAN'
import AcceptedHigh423OriginalProofTermsAttachedToTheExactNativeEighthDec28
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
example {a b c:ℕ}(st:Strict a b c)(sc:ScopeRankTopGuard0711 W193 a b c)(cap:deficit a b c≤3*b)
 (hn:U2UnpaidActualHighAxisStratumDec25 a b c)(miss:¬U2FullyPaid679AndTrueScalar661Dec26 a b c):
 2≤deficit a b c-L a b ∧ deficit a b c-L a b≤423:=
 actual_all_original_high_nonpay_with_the_true_W193_rank_top_has_only_defect_two_through_423_dec28 st sc cap hn miss
#print axioms actual_all_original_high_nonpay_with_the_true_W193_rank_top_has_only_defect_two_through_423_dec28
LEAN
if ! /usr/bin/time -v timeout 300 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditAttachedExactHigh423TheoremDec28.lean > ATTACH-EXACT-TYPE-AXIOMS.log 2>&1;then tail -120 ATTACH-EXACT-TYPE-AXIOMS.log;exit 84;fi
python3 - <<'AUDIT1'
import re,json
from pathlib import Path
s=Path('ATTACH-EXACT-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
found=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
assert len(found)==1 and found[0][0]=='RectangularH3.Backwards107.YearEnd.actual_all_original_high_nonpay_with_the_true_W193_rank_top_has_only_defect_two_through_423_dec28'
assert set(found[0][1].replace(',',' ').split())<={'propext','Classical.choice','Quot.sound'}
Path('ATTACH-EXACT-TYPE-AXIOMS.json').write_text(json.dumps({'original_type_and_body_exact_donor':True,'axioms':found},indent=2)+'\n')
AUDIT1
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
# Persist just the checked proof terms independent K succeeded even if the
# subsequent precise official frontend consumer encounters a typing error.
early="$W/early";mkdir "$early"
cp "$att.olean" "$att.olean.selected.tsv" "$att.olean.compared.tsv" "$gen.lean" \
 ATTACH-GENERATOR-STRICT.log ATTACH-EXACT-ACCEPTED-PROOF-KERNEL.log ATTACH-INDEPENDENT-K.log \
 AuditAttachedExactHigh423TheoremDec28.lean ATTACH-EXACT-TYPE-AXIOMS.log ATTACH-EXACT-TYPE-AXIOMS.json \
 EXACT-ACTUAL-EIGHTH-PARENT-SHA256.txt OFFICIAL-EXACT-PARENT-AND-DONOR-PINS.json "$early/"
# Keep the actual successfully checked Eighth parent with the early attach.
cp "$p" "$early/$eighth.olean"
(cd "$early";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/early-sums";cp "$W/early-sums" SHA256SUMS
outname=H3-Actual-Accepted-High423-Proof-Terms-Kernel-Attached-To-Verified-Eighth-Root-Exact-Type-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
if ! /usr/bin/time -v timeout 600 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > OFFICIAL-STRICT.log 2>&1;then tail -120 OFFICIAL-STRICT.log;exit 85;fi
if ! /usr/bin/time -v timeout 480 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$a.lean" > OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.log 2>&1;then tail -120 OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.log;exit 86;fi
python3 - <<'AUDIT2'
import re,json
from pathlib import Path
s=Path('OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
ns='RectangularH3.Backwards107.YearEnd.NativeSixAfterTrueEighthWithExactlyOriginalHighSecondAllPivotGuardsAndTheActuallyCheckedFiniteDefect423Dec28.'
expected={ns+x for x in ['all_true_original_pivots_at_any_scope_inside_W193_are_equivalent_to_the_same_with_checked_finite_defect423','exact_second_scope_is_inside_the_original_W193','exact_original_second_pair_only_adds_the_checked_finite_defect_to_its_high_component','exactCurrent']}
found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',')if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==expected,(found,expected)
Path('OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.json').write_text(json.dumps({'exact_type_examples':4,'axioms':found,'effect':'Original high input equivalent with finite-defect necessary guard; no nine-input increment. Preserve Eighth and other five.'},indent=2)+'\n')
AUDIT2
if ! /usr/bin/time -v timeout 600 "$B/leanchecker" -v "$m" > OFFICIAL-INDEPENDENT-K.log 2>&1;then tail -120 OFFICIAL-INDEPENDENT-K.log;exit 87;fi
grep -F "replaying $m" OFFICIAL-INDEPENDENT-K.log
last="$W/last";mkdir "$last"
cp "$m.olean" "$m.lean" "$a.lean" OFFICIAL-STRICT.log OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.log OFFICIAL-EXACT-FOUR-TYPE-AXIOMS.json OFFICIAL-INDEPENDENT-K.log EXACT-ACTUAL-EIGHTH-PARENT-SHA256.txt OFFICIAL-EXACT-PARENT-AND-DONOR-PINS.json "$last/"
sha256sum "$att.olean" > "$last/EXACT-ATTACHED-PARENT-SHA256.txt"
# A single final root delta includes the exact already checked intermediate
# Eighth and attached high proof, not just the new terminal object.
cp "$p" "$last/$eighth.olean"
cp "$att.olean" "$att.olean.selected.tsv" "$att.olean.compared.tsv" \
  ATTACH-EXACT-ACCEPTED-PROOF-KERNEL.log ATTACH-INDEPENDENT-K.log ATTACH-EXACT-TYPE-AXIOMS.json "$last/"
(cd "$last";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-sums";cp "$W/final-sums" SHA256SUMS
outname=H3-Actual-Native-Six-After-Verified-Eighth-And-Exact-High423-Original-Second-All-Other-Ports-Unchanged-Strict-Type-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
