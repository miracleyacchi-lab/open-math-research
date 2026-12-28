#!/usr/bin/env bash
set -euo pipefail
umask 077
# Selected original high-second kernel bridge only. No workflow creation/trigger, git writes, cache publication, or submission.
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
script_file=$(readlink -f "$0"); actual_script_sha=$(sha256sum "$script_file" | cut -d' ' -f1)
[[ "$actual_script_sha" == "$CAPSULE_SHA" ]] || { echo ERROR_capsule_SHA; exit 70; }
W=$(mktemp -d "$RUNNER_TEMP/h3-u3-actual-selected-423.XXXXXXXX"); mkdir -p "$W/cap" "$W/pins" "$W/results"
# R4 transport only: R3 job 161584181963 produced and kernel checked
# the selected original object, but 1,186,576 compressed bytes exceeded
# the single-return cap. Use individually capped, SHA-pinned exact pieces.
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
cd "$W"; df -Pk "$W"; grep -E '^Mem(Total|Available):' /proc/meminfo
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9500000)}'
INDEX_COMMIT=216bdf848fbd977dd98acc1b9e8f2bfe1ba1880a
INDEX_PATH=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-Selected-High423-Exact-Slim134-Dec28/exact-donor-and-standard-pinned-index.json
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$INDEX_COMMIT/$INDEX_PATH" -o donor-index.json
printf '47712c1bd1fd0ebf28309bbc29b0f3b15b0801e8f9bb52ed4e362ad1a9133118  donor-index.json\n' | sha256sum -c -
python3 - "$W" <<'FETCH_EXACT'
import hashlib,json,pathlib,base64,subprocess,tarfile,re,sys
w=pathlib.Path(sys.argv[1]);index=json.loads((w/'donor-index.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
def fetch(commit,path):
 assert re.fullmatch(r'[0-9a-f]{40}',commit) and not path.startswith('/') and '..' not in pathlib.PurePosixPath(path).parts
 assert re.fullmatch(r'[A-Za-z0-9_./-]+',path),path
 url=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{commit}/{path}'
 return subprocess.check_output(['curl','--proto','=https','--tlsv1.2','-fsSL','--retry','2','--max-time','180',url])
def safe_extract(src,dest):
 with tarfile.open(src,'r:xz') as t:
  for member in t.getmembers():
   n=pathlib.PurePosixPath(member.name);assert member.isfile() and not n.is_absolute() and '..' not in n.parts,(member.name,member.type)
   f=dest.joinpath(*n.parts);f.parent.mkdir(parents=True,exist_ok=True)
   b=t.extractfile(member).read();assert not f.exists();f.write_bytes(b)
  for row in (dest/'SHA256SUMS').read_text().splitlines():
   h,n=row.split('  ',1);assert not pathlib.PurePosixPath(n).is_absolute() and '..' not in pathlib.PurePosixPath(n).parts
   assert H((dest/n).read_bytes())==h,n
p=index['pack'];dst=w/'donors.tar.xz'
with dst.open('xb')as f:
 for j,part in enumerate(p['parts']):
  assert j==part['i'];b=base64.b64decode(fetch(part['commit'],part['path']),validate=True)
  assert len(b)==part['n'] and H(b)==part['sha256'],j;f.write(b)
assert dst.stat().st_size==p['bytes'] and H(dst.read_bytes())==p['sha256']
safe_extract(dst,w/'cap')
assert len((w/'cap'/'SHA256SUMS').read_text().splitlines())==p['members_sha_verified']
rawprov=json.loads((w/'cap'/'RESEARCH-ORIGINAL-PROVENANCE.json').read_text())
assert len(rawprov['raw_members'])==p['raw_members']
for path,v in rawprov['raw_members'].items():
 data=(w/'cap'/path).read_bytes();assert len(data)==v['bytes'] and H(data)==v['raw_SHA256'],path

# R2: only the four exact original raw donors observed missing in run 52249793614.
bb=base64.b64decode(fetch('ef4ff5392a6608b3ad81c70a8ad335e3fb0a18a9','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-Selected-High423-Exact-Slim134-Dec28/observed-four-original-donor-addon-R2.tar.xz.b64'),validate=True)
assert len(bb)==263848 and H(bb)=='7c7b4767cac55da30987b06416281716f904f07b9ef1ef4b4d5d9e1ccc3448fc'
ad=w/'r2-four-donor.tar.xz';ad.write_bytes(bb);dest=w/'r2-four-donor';safe_extract(ad,dest)
pv=json.loads((dest/'observed-original-four-provenance.json').read_text());assert len(pv['raw_members'])==4
assert pv['original_actual_failure']['run']==52249793614
for path,v in pv['raw_members'].items():
 data=(dest/path).read_bytes();assert len(data)==v['bytes'] and H(data)==v['raw_SHA256'],path
 assert not (w/'cap'/path).exists(),path
 (w/'cap'/path).write_bytes(data)
with (w/'cap'/'providers.tsv').open('a') as f:
 f.write((dest/'addon-providers.tsv').read_text())
(w/'cap'/'R2-FOUR-DONOR-PROVENANCE.json').write_bytes((dest/'observed-original-four-provenance.json').read_bytes())
(w/'results'/'R2-FOUR-DONOR-SHA256SUMS').write_bytes((dest/'SHA256SUMS').read_bytes())
print('R2_OBSERVED_FOUR_DONORS_EXACT',4,'PREVIOUS_MISSING_DECL_OR_COMPARE_ONLY',flush=True)
s=index['standard'];bb=base64.b64decode(fetch(s['commit'],s['path']),validate=True);assert len(bb)==s['bytes'] and H(bb)==s['sha256'];std=w/'stdaddon.tar.xz';std.write_bytes(bb);safe_extract(std,w/'pins')
u=index['prior_verified_U2_pin'];bb=fetch(u['commit'],u['path']);assert H(bb)==u['sha256'];old=w/'prior-u2-pins.tar.xz';old.write_bytes(bb)
with tarfile.open(old,'r:xz')as t:
 b=t.extractfile(u['member']).read();assert H(b)==u['member_sha256'];(w/'prior-verified-u2-standard-facets.tsv.gz').write_bytes(b)
print('ORIGINAL_SELECTED_RAW_EXACT',len(rawprov['raw_members']),'DONOR_PARTS',len(p['parts']),'OLD_6024_FULL_IMPORT_AVOIDED',flush=True)
FETCH_EXACT

# Fixed official runtime and exact pinned Mathlib checkout, the already successful U2 bootstrap path.
cd "$W"
ML=0df444a360eaa60ab8c11dca51a86af692955474; LVER=4.33.1
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 320 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o runtime.tar.zst
printf '%s  runtime.tar.zst\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 | sha256sum -c - | tee "$W/results/runtime-archive-sha.log"
timeout 180 tar --zstd -xf runtime.tar.zst
fixed_bin="$W/lean-$LVER-linux/bin"; export PATH="$fixed_bin:$PATH" LEAN_NUM_THREADS=1
"$fixed_bin/lean" --version | tee "$W/results/runtime-lean-version.txt"
grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' "$W/results/runtime-lean-version.txt"
git init -q mathlib; git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 250 git -C mathlib fetch -q --depth=1 --no-tags origin "$ML"
git -C mathlib checkout -q --detach FETCH_HEAD; test "$(git -C mathlib rev-parse HEAD)" = "$ML"
cd "$W/mathlib"; printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c - | tee "$W/results/mathlib-manifest-pin.log"
mapfile -t DIRECT < "$W/pins/mathlib-cache-roots.txt"; (( ${#DIRECT[@]} > 0 ))
timeout 800 lake exe cache get "${DIRECT[@]}"
git diff --exit-code -- lake-manifest.json lean-toolchain
LP=$(lake env printenv LEAN_PATH); STDPATH=$(python3 -c 'import os,sys;print(":".join(os.path.realpath(p) for p in sys.argv[1].split(":") if p))' "$LP")
export LEAN_PATH="$STDPATH" LEAN_KERNEL_PATH="$STDPATH"
python3 "$W/pins/verify_exact_selected_standard.py" "$W/pins" "$W/prior-verified-u2-standard-facets.tsv.gz" | tee "$W/results/exact-standard-facets.log"
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
# Declared actual base only. raw/donor is not in LEAN_PATH; it is solely readModuleData data.
CAP="$W/cap"; R="$W/results"; RV="$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$R:$CAP/raw/base:$STDPATH:$RV" LEAN_KERNEL_PATH="$R:$CAP/raw/base:$STDPATH:$RV"
export H3_VERIFIED_REAL_PROVIDERS="$R:$CAP/raw/base:$STDPATH:$RV"
gen=KernelSelectHigh423OnExactSlim134Dec28
sel=SelectedActualOriginalHighNonpayDeclsOnExactSlim134Dec28
m=ActualW193HighOriginalSecondConsumesOnlyTheOld134ListAndOld121PaidGateToRestrictItsTrueResidualDefectToTwoThrough423Dec28
a=AuditActualW193HighNonpay423TwoExactTypesDec28
cd "$CAP"
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$gen.lean" > "$R/GENERATOR-STRICT.log" 2>&1; then tail -120 "$R/GENERATOR-STRICT.log"; exit 71; fi
# Generator phase is distinct from normal frontend strict. It reads exact original values and runs kernel replay doCheck.
if ! /usr/bin/time -v timeout 360 "$fixed_bin/lean" -j1 -M3350 --run "$gen.lean" parents.txt providers.tsv requested-original-exact-declarations.txt base-original-names-requiring-exact-donor-type-value-compare.txt "$sel" "$R/$sel.olean" > "$R/SELECTED-ORIGINAL-KERNEL-REPLAY.log" 2>&1; then
  grep -E 'MISSING_EXACT|mismatch|error:|RAW_PROVIDERS|original selected' "$R/SELECTED-ORIGINAL-KERNEL-REPLAY.log" || true
  tail -60 "$R/SELECTED-ORIGINAL-KERNEL-REPLAY.log"; exit 72
fi
# A generated object is accepted only after exact source type/body comparisons and independent K.
test -s "$R/$sel.olean"; grep -F 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ' "$R/SELECTED-ORIGINAL-KERNEL-REPLAY.log"
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$sel" > "$R/SELECTED-ORIGINAL-INDEPENDENT-K.log" 2>&1; then tail -120 "$R/SELECTED-ORIGINAL-INDEPENDENT-K.log"; exit 73; fi
grep -F "replaying $sel" "$R/SELECTED-ORIGINAL-INDEPENDENT-K.log"
# R3 actual observed frontend repair only: the selected imports do not
# include the unneeded PaperPencil namespace. Original source bytes and both
# repaired source hashes are checked before writing fresh copies.
cp "$gen.lean" "$R/"
python3 - "$CAP" "$R" "$m" "$a" <<'FIX_OBSERVED'
import pathlib,sys,hashlib,json
cap,R,m,a=sys.argv[1:];cap=pathlib.Path(cap);R=pathlib.Path(R)
H=lambda b:hashlib.sha256(b).hexdigest()
pins={m:('d0c0254a82103f8a63b6b8d14eca8205b52e85dafddf12d5d20ae9778a1179c8','f9d770497b848af8e239d0d467adb3029ca5ccc166449cd6398e98a4b97c8e88'),a:('4f2a2c8f41168dd73905d0850523967f334915d18ffa99e89c7b65a46bd66d51','71dc97ffde9b06abd7ceda66a8f8886291e4e1e3042ff25a81fd116b0eac1075')}
for n,(old,new) in pins.items():
 b=(cap/(n+'.lean')).read_bytes();assert H(b)==old
 line=b'open RectangularH3.Gale RectangularH3.PaperPencil';assert b.count(line)==1
 c=b.replace(line,b'open RectangularH3.Gale');assert H(c)==new
 (R/(n+'.lean')).write_bytes(c)
(R/'R3-OBSERVED-ONLY-SOURCE-FIX.json').write_text(json.dumps({'previous_job':161582274324,'observed':'unknown namespace RectangularH3.PaperPencil only; selected kernel replay and independent K passed, no returned raw','source_hashes':pins},indent=2)+'\n')
FIX_OBSERVED
cp "$CAP/requested-original-exact-declarations.txt" "$R/"
{
 printf 'import %s\n' "$sel"
 while IFS= read -r n;do test -z "$n" || printf '#print axioms %s\n' "$n";done < "$R/requested-original-exact-declarations.txt"
} > "$R/AuditSelectedActualOriginalHigh423NamedRootsDec28.lean"
cd "$R"
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelectedActualOriginalHigh423NamedRootsDec28.lean > SELECTED-ORIGINAL-NAMED-AXIOMS.log 2>&1; then tail -100 SELECTED-ORIGINAL-NAMED-AXIOMS.log; exit 78; fi
python3 - <<'SELECTED_AUDIT'
import pathlib,re,json
p=pathlib.Path('.')
s=(p/'SELECTED-ORIGINAL-NAMED-AXIOMS.log').read_text();assert 'sorryAx' not in s
allowed={'propext','Classical.choice','Quot.sound'}
wanted=set((p/'requested-original-exact-declarations.txt').read_text().splitlines())
found={}
for n,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 a=[x.strip() for x in raw.split(',') if x.strip()];assert set(a)<=allowed,(n,a)
 assert n not in found;found[n]=a
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==wanted,(wanted-set(found),set(found)-wanted)
(p/'selected-original-named-exact-axioms.json').write_text(json.dumps({'raw_selected_proof_and_type_equal_to_original':True,'allowed':sorted(allowed),'roots':found},indent=2)+'\n')
SELECTED_AUDIT
# No accepted generated result is held hostage to the subsequent frontend.
# This early package is a distinct kernel-generated path, not frontend theorem.
printf '%s  %s\n%s\n%s\n' "$actual_script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
cp "$W/donor-index.json" "$R/original-donor-and-standard-index.json"
cp "$CAP/R2-FOUR-DONOR-PROVENANCE.json" "$R/"
early="$W/selected-early";mkdir -p "$early"
cp "$sel.olean" "$sel.olean.selected.tsv" "$sel.olean.compared.tsv" "$gen.lean" \
 GENERATOR-STRICT.log SELECTED-ORIGINAL-KERNEL-REPLAY.log SELECTED-ORIGINAL-INDEPENDENT-K.log \
 AuditSelectedActualOriginalHigh423NamedRootsDec28.lean SELECTED-ORIGINAL-NAMED-AXIOMS.log selected-original-named-exact-axioms.json \
 requested-original-exact-declarations.txt original-donor-and-standard-index.json R2-FOUR-DONOR-PROVENANCE.json R2-FOUR-DONOR-SHA256SUMS \
 R3-OBSERVED-ONLY-SOURCE-FIX.json CAPSULE-PIN.txt exact-standard-facets.log runtime-lean-version.txt runtime-archive-sha.log mathlib-manifest-pin.log "$early/"
(
cd "$early"
find . -maxdepth 1 -type f -printf '%f\n' | LC_ALL=C sort | while IFS= read -r f;do sha256sum "$f";done > "$W/selected-early-sums"
cp "$W/selected-early-sums" SHA256SUMS
outname=H3-Actual-Selected-Original-High423-Kernel-Replay-Only-Exact-Roots-And-Independent-K-R4-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname"
)
# Now continue the distinct actual frontend consumer from that same raw.

if ! /usr/bin/time -v timeout 220 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > BRIDGE-STRICT.log 2>&1; then tail -120 BRIDGE-STRICT.log; exit 74; fi
test -s "$m.olean"
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$a.lean" > BRIDGE-TYPE-AXIOM.log 2>&1; then tail -120 BRIDGE-TYPE-AXIOM.log; exit 75; fi
python3 - <<'AUDIT'
import re,json
from pathlib import Path
s=Path('BRIDGE-TYPE-AXIOM.log').read_text();allowed={'propext','Classical.choice','Quot.sound'};ns='RectangularH3.Backwards107.YearEnd.'
expected={ns+'actual_all_original_high_nonpay_with_the_true_W193_rank_top_has_only_defect_two_through_423_dec28',ns+'U2OnlyActualRawGateOnHighNativeNonpayWithFiniteDefect423Dec28',ns+'actual_original_high_second_raw_port_iff_same_genuine_guards_and_the_finite_defect_range_423_dec28'}
assert 'sorryAx' not in s
found={}
for a,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip()for x in b.split(',')if x.strip()];assert set(v)<=allowed,(a,v);assert a not in found;found[a]=v
for a in re.findall(r"'([^']+)' does not depend on any axioms",s):assert a not in found;found[a]=[]
assert set(found)==expected,(found,expected)
Path('exact-bridge-two-type-examples-and-three-named-axiom-audits.json').write_text(json.dumps({'exact_type_examples_compiled':2,'declarations':found,'allowed':sorted(allowed)},indent=2)+'\n')
AUDIT
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$m" > BRIDGE-INDEPENDENT-K.log 2>&1; then tail -120 BRIDGE-INDEPENDENT-K.log; exit 76; fi
grep -F "replaying $m" BRIDGE-INDEPENDENT-K.log
printf '%s  %s\n%s\n%s\n' "$actual_script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
cp "$W/donor-index.json" "$R/original-donor-and-standard-index.json"
cp "$W/cap/R2-FOUR-DONOR-PROVENANCE.json" "$R/"
cat > VERIFICATION-STATUS.txt <<'STATUS'
Exact fixed 3544 standard/runtime closure, 21264 present facets. Generator strict and original selected kernel replay with exact base type/value compare, all selected original type/proof/body equal, new selected raw independent K; ordinary actual W193 high port finite-defect bridge strict and exact two type examples, named per-declaration std3 axiom audit, independent K. No official top integration or full-input closure claimed by this return.
STATUS
find . -maxdepth 1 -type f -printf '%f\n' | LC_ALL=C sort | while IFS= read -r f; do sha256sum "$f"; done > "$W/output-sha256sums"
cp "$W/output-sha256sums" SHA256SUMS
outname=H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz
artifact="$W/$outname"; tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS; printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname"
