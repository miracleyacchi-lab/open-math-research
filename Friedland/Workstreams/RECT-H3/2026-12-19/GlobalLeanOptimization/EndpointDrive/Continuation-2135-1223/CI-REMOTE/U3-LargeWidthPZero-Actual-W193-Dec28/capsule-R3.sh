#!/usr/bin/env bash
set -euo pipefail
umask 077
# Selected original high-second kernel bridge only. No workflow creation/trigger, git writes, cache publication, or submission.
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
script_file=$(readlink -f "$0"); actual_script_sha=$(sha256sum "$script_file" | cut -d' ' -f1)
[[ "$actual_script_sha" == "$CAPSULE_SHA" ]] || { echo ERROR_capsule_SHA; exit 70; }
W=$(mktemp -d "$RUNNER_TEMP/h3-u3-pzero-high423-arithmetic.XXXXXXXX"); mkdir -p "$W/cap" "$W/pins" "$W/results"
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
  listed=set()
  for row in (dest/'SHA256SUMS').read_text().splitlines():
   h,n=row.split('  ',1);assert not pathlib.PurePosixPath(n).is_absolute() and '..' not in pathlib.PurePosixPath(n).parts
   assert H((dest/n).read_bytes())==h,n
   assert n not in listed,n;listed.add(n)
  assert listed=={str(x.relative_to(dest)) for x in dest.rglob('*') if x.is_file()}-{'SHA256SUMS'}
  print('ALL_ARCHIVE_EXACT_MEMBERS',src.name,len(listed),flush=True)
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
s=index['standard'];bb=base64.b64decode(fetch(s['commit'],s['path']),validate=True);assert len(bb)==s['bytes'] and H(bb)==s['sha256'];std=w/'stdaddon.tar.xz';std.write_bytes(bb);safe_extract(std,w/'pins')
u=index['prior_verified_U2_pin'];bb=fetch(u['commit'],u['path']);assert H(bb)==u['sha256'];old=w/'prior-u2-pins.tar.xz';old.write_bytes(bb)
with tarfile.open(old,'r:xz')as t:
 b=t.extractfile(u['member']).read();assert H(b)==u['member_sha256'];(w/'prior-verified-u2-standard-facets.tsv.gz').write_bytes(b)

# Restore ONLY the actually returned high423 selected proof and frontend
# raw, not the prior selector run. Keep the accepted parent module names.
cap=w/'newcap';cap.mkdir()
bb=base64.b64decode(b''.join(fetch('aae1691eb244b4ada13bcb91f1493e5c971bde93','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-LargeWidthPZero-Actual-W193-Dec28/H3-Original-Two-Old-High-Small-Defect-Arithmetic-Raws-And-Exact-Pzero-Consumer-On-Accepted-High423-Dec28.tar.xz.b64').split()),validate=True)
assert len(bb)==520984 and H(bb)=='d8169012bda140743ddf6f60b686227a313216a1d70e798c6c5ca46266cea110'
ns=w/'new-two-donors.tar.xz';ns.write_bytes(bb);safe_extract(ns,cap)
assert len((cap/'SHA256SUMS').read_text().splitlines())==12
prov=json.loads((cap/'ADDITIONAL-TWO-EXACT-OLD-PROVENANCE.json').read_text())
assert len(prov)==2
for n,pin in prov.items():
 p=cap/'donor'/(n+'.olean')
 assert H(p.read_bytes())==pin['raw_SHA256'] and p.stat().st_size==pin['bytes']
(cap/'base').mkdir()
for p in (w/'cap'/'raw'/'base').glob('*.olean'):(cap/'base'/p.name).write_bytes(p.read_bytes())
assert len(list((cap/'base').glob('*.olean')))==15
n='U2ExactFiniteNativeDenominatorTestForAllLargeDPeriods1225.olean';p=w/'cap'/'raw'/'donor'/n
assert H(p.read_bytes())=='cee479867c40688b743954628f359d58e6ad54e0a3d21cbd3b002d48c5edf404'
(cap/'donor'/n).write_bytes(p.read_bytes())
bb=b''
for c,p,n,h in [
 ('75b4dd6a126acac728e552a8386848ef26f561a5','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part000.b64.txt',600000,'a83594b0bb47f44fd124b1923705fb1ced1b5a4988ad653f1e84313633afc3fb'),
 ('9674d7819058404c6badaccbb99de29cf47ea446','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part001.b64.txt',600000,'38721892cd7ba151f212a5f7f64f1a295f5cf5bac9284dfb3278e045b76e1cb2'),
 ('36826d77aede27942dc1dd4a7bed81500a5ff4f5','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586620159-H3-Actual-Selected-Original-High423-W193-Exact-Bounded-Defect-Port-Bridge-With-Original-Kernel-Replay-And-Separate-Frontend-K-R4-Dec28.tar.xz.part002.b64.txt',85432,'072f8984b8e4a1ccbf4428eb4450b41212ae3617ff090a8f394d2b22e7344489')]:
 b=base64.b64decode(b''.join(fetch(c,p).split()),validate=True);assert len(b)==n and H(b)==h;bb+=b
assert len(bb)==1285432 and H(bb)=='a695611492ae58b2ccb8844d3dbeb0df7a0fd516008c957b570620debd2ba36f'
rp=w/'actual-high423-already-accepted.tar.xz';rp.write_bytes(bb);dest=w/'actual-high423';safe_extract(rp,dest)
# Actual received R4 final archive has 28 recorded members (not 27).
# Whole archive and every part SHA already match; audit every actual member.
expected=(dest/'SHA256SUMS').read_text().splitlines()
assert len(expected)==28, len(expected)
assert {r.split('  ',1)[1] for r in expected}=={str(x.relative_to(dest)) for x in dest.rglob('*') if x.is_file()}-{'SHA256SUMS'}
print('REUSED_ACCEPTED_R4_FINAL_ARCHIVE_28_OF_28_MEMBERS',flush=True)
for n,h in [
 ('SelectedActualOriginalHighNonpayDeclsOnExactSlim134Dec28.olean','8a7a18cc36c606f19d02edce682725aaa302b4988d77cbcbd8d3a0089d12b6e2'),
 ('ActualW193HighOriginalSecondConsumesOnlyTheOld134ListAndOld121PaidGateToRestrictItsTrueResidualDefectToTwoThrough423Dec28.olean','e1c5e81147ddf6007d7e6e7af3cb46c046d2a7a35866af4d1bc43b044497e9a5')]:
 b=(dest/n).read_bytes();assert H(b)==h;(cap/'base'/n).write_bytes(b)
assert len(list((cap/'base').glob('*.olean')))==17
assert len(list((cap/'donor').glob('*.olean')))==3
print('ACTUAL_HIGH423_FRONTEND_AND_SELECTED_REUSED_NO_193_REPLAY; EXTRA_ORIGINAL_OLD_RAW',2,flush=True)
print('ORIGINAL_SELECTED_RAW_EXACT',len(rawprov['raw_members']),'DONOR_PARTS',len(index['pack']['parts']),'OLD_6024_FULL_IMPORT_AVOIDED',flush=True)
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
mapfile -t DIRECT < "$W/pins/mathlib-cache-roots.txt"; DIRECT+=(Mathlib.Tactic.IntervalCases); (( ${#DIRECT[@]} > 0 ))
timeout 800 lake exe cache get "${DIRECT[@]}"
git diff --exit-code -- lake-manifest.json lean-toolchain
LP=$(lake env printenv LEAN_PATH); STDPATH=$(python3 -c 'import os,sys;print(":".join(os.path.realpath(p) for p in sys.argv[1].split(":") if p))' "$LP")
export LEAN_PATH="$STDPATH" LEAN_KERNEL_PATH="$STDPATH"
python3 "$W/pins/verify_exact_selected_standard.py" "$W/pins" "$W/prior-verified-u2-standard-facets.tsv.gz" | tee "$W/results/exact-standard-facets.log"
python3 - "$W" <<'EXTRA_STANDARD' | tee "$W/results/additional-standard-one-six-facets.log"
import sys,pathlib,hashlib
w=pathlib.Path(sys.argv[1]);base=w/'mathlib'/'.lake'/'build'/'lib'/'lean'
rows=(w/'newcap'/'ADDITIONAL-ONE-STANDARD-SIX-FACETS.tsv').read_text().splitlines();assert len(rows)==6
for row in rows:
 n,k,ext,sz,h=row.split('\t');assert n=='Mathlib.Tactic.IntervalCases' and k=='mathlib-main'
 p=(base/(n.replace('.','/')+'.olean')).with_suffix(ext)
 assert p.is_file() and p.stat().st_size==int(sz)
 with p.open('rb')as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
print('EXACT_EXTRA_STANDARD_1_MODULE_SIX_FACETS')
EXTRA_STANDARD
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
CAP="$W/newcap";R="$W/results";RV="$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$R:$CAP/base:$STDPATH:$RV" LEAN_KERNEL_PATH="$R:$CAP/base:$STDPATH:$RV"
export H3_VERIFIED_REAL_PROVIDERS="$R:$CAP/base:$STDPATH:$RV"
gen=KernelSelectOnlyOriginalHighPZeroArithmeticDeclsOnActualHigh423Dec28
sel=SelectedActualOriginalHighPZeroArithmeticDeclsOnExactHigh423Dec28
m=ActualHighOriginalSecondAtEveryWidthAtLeast179000NeedsOnlyTheTrueUnroundedPaper661ZeroPrivateChartDec28R2
a=AuditActualHighOriginalSecondAtEveryWidthAtLeast179000NeedsOnlyTheTrueUnroundedPaper661ZeroPrivateChartDec28R2
cd "$CAP"
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$gen.lean" > "$R/GENERATOR-STRICT.log" 2>&1;then tail -100 "$R/GENERATOR-STRICT.log";exit 71;fi
if ! /usr/bin/time -v timeout 240 "$fixed_bin/lean" -j1 -M3350 --run "$gen.lean" parent-imports.txt providers.tsv requested-original-exact-declarations.txt base-original-names.txt "$sel" "$R/$sel.olean" > "$R/SELECTED-KERNEL-REPLAY.log" 2>&1;then tail -120 "$R/SELECTED-KERNEL-REPLAY.log";exit 72;fi
grep -F 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ' "$R/SELECTED-KERNEL-REPLAY.log"
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$sel" > "$R/SELECTED-INDEPENDENT-K.log" 2>&1;then tail -100 "$R/SELECTED-INDEPENDENT-K.log";exit 73;fi
grep -F "replaying $sel" "$R/SELECTED-INDEPENDENT-K.log"
cp "$gen.lean" "$m.lean" "$a.lean" requested-original-exact-declarations.txt ADDITIONAL-TWO-EXACT-OLD-PROVENANCE.json "$R/"
cp "$W/donor-index.json" "$R/old-accepted-parent-index.json"
cd "$R"
{
 printf 'import %s\n' "$sel"
 while IFS= read -r n;do test -z "$n" || printf '#print axioms %s\n' "$n";done < requested-original-exact-declarations.txt
} > AuditSelectedOriginalHighPZeroArithmeticThreeRootsDec28.lean
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelectedOriginalHighPZeroArithmeticThreeRootsDec28.lean > SELECTED-AXIOMS.log 2>&1;then tail -100 SELECTED-AXIOMS.log;exit 74;fi
python3 - <<'AUDIT_SELECTED'
import re,json
from pathlib import Path
s=Path('SELECTED-AXIOMS.log').read_text();assert 'sorryAx' not in s
found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==set(Path('requested-original-exact-declarations.txt').read_text().splitlines())
Path('selected-axioms.json').write_text(json.dumps(found,indent=2)+'\n')
AUDIT_SELECTED
printf '%s  %s\n%s\n%s\n' "$actual_script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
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
# Preserve the verified selected numerical original terms first.
early="$W/early";mkdir "$early"
cp "$sel.olean" "$sel.olean.selected.tsv" "$sel.olean.compared.tsv" "$gen.lean" \
 GENERATOR-STRICT.log SELECTED-KERNEL-REPLAY.log SELECTED-INDEPENDENT-K.log \
 AuditSelectedOriginalHighPZeroArithmeticThreeRootsDec28.lean SELECTED-AXIOMS.log selected-axioms.json \
 requested-original-exact-declarations.txt ADDITIONAL-TWO-EXACT-OLD-PROVENANCE.json old-accepted-parent-index.json \
 CAPSULE-PIN.txt exact-standard-facets.log additional-standard-one-six-facets.log runtime-lean-version.txt "$early/"
(cd "$early";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/early-sums";cp "$W/early-sums" SHA256SUMS
outname=H3-Actual-Selected-Three-Original-High-Small-Defect-Arithmetic-Roots-Exact-Kernel-On-Accepted-High423-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
if ! /usr/bin/time -v timeout 240 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > FRONTEND-STRICT.log 2>&1;then tail -160 FRONTEND-STRICT.log;exit 75;fi
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$a.lean" > FRONTEND-TYPE-AXIOMS.log 2>&1;then tail -120 FRONTEND-TYPE-AXIOMS.log;exit 76;fi
python3 - <<'AUDIT_NEW'
import re,json
from pathlib import Path
s=Path('FRONTEND-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
ns='RectangularH3.Backwards107.YearEnd.'
want={ns+n for n in ['actual_high_original_width_pays_its_unrounded_volume_dec28','actual_high_original_native_nonpay_at_defect_two_or_more_has_nonzero_remainder_dec28','actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_two_dec28','actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_three_or_four_dec28','actual_large_width_high_second_has_the_exact_positive_paper_661_pzero_budget_dec28','actual_high_original_port_iff_finite_width_and_defect_when_the_original_physical_pzero_theorem_is_supplied_dec28','OriginalUnroundedPaper661PZeroSupplyDec28','U2OnlyActualRawGateOnHighNativeNonpayWithFiniteWidthAndDefectDec28']}
found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want,(found,want)
Path('FRONTEND-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_types':6,'axioms':found,'physical_supply':'still separate; no grid or official cut claimed'},indent=2)+'\n')
AUDIT_NEW
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$m" > FRONTEND-INDEPENDENT-K.log 2>&1;then tail -120 FRONTEND-INDEPENDENT-K.log;exit 77;fi
grep -F "replaying $m" FRONTEND-INDEPENDENT-K.log
last="$W/last";mkdir "$last"
cp "$m.olean" "$m.lean" "$a.lean" FRONTEND-STRICT.log FRONTEND-TYPE-AXIOMS.log FRONTEND-EXACT-TYPES-AXIOMS.json FRONTEND-INDEPENDENT-K.log CAPSULE-PIN.txt old-accepted-parent-index.json "$last/"
sha256sum "$sel.olean" > "$last/EXACT-SELECTED-ARITHMETIC-PARENT-SHA256.txt"
(cd "$last";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-sums";cp "$W/final-sums" SHA256SUMS
outname=H3-Actual-High423-Unbounded-Large-Width-Only-Needs-The-Exact-Original-Pzero-Physical-Supplier-Strict-Type-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
