#!/usr/bin/env bash
# No old native or Mathlib import. One previously unverified pure A-scope intersection.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-actual-fa931-intersection.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
cd "$W"
awk '/^MemAvailable:/{exit($2<7500000)}' /proc/meminfo
LVER=4.33.1; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 300 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG"|sha256sum -c -
tar --zstd -xf lean.tar.zst; rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH" LEAN_NUM_THREADS=1
lean --version | tee lean.version
mkdir -p old new
# Actual previous pure proof: exact Git readback and exact old raw; never recompile/recheck old math.
python3 - <<'PYOLD'
import urllib.request,hashlib,base64,tarfile,io,pathlib
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/e4632d36b597faa1774ec737a99f5857b9ffef12/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161648337483-H3-Native-A949-B5618-ACTUAL-Exact-Conditional-Box-Algebra-Pure-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt'
H=lambda b:hashlib.sha256(b).hexdigest()
with urllib.request.urlopen(urllib.request.Request(url,headers={'Connection':'close'}),timeout=90) as r:s=r.read(58718)
assert len(s)==58717 and H(s)=='9da828657aa55da385ad5e08b415c3e6e0f509578f291ebe0e4167951abda620'
assert hashlib.sha1(f'blob {len(s)}\0'.encode()+s).hexdigest()=='a75bdd1ff10ca76d9f8a0006b8aaa474621b7176'
b=base64.b64decode(s);assert len(b)==44036 and H(b)=='a387355e354718b5e900cfbdd062f4334f71c6a7dacaf25e02760655892a6c11'
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
 n='H3ExactNativeCapProofAlgebraDec28.olean';q=t.extractfile(n).read();assert len(q)==152632 and H(q)=='69816071364a4e813bdc44d7edccbe2b56c433084246be5a3189ec9a6d2cd243';pathlib.Path('old',n).open('xb').write(q)
print('exact accepted original pure parent recovered, no old proof re-run')
PYOLD
export LEAN_PATH="$W/new:$W/old" LEAN_KERNEL_PATH="$W/new:$W/old"
cat > "$W/measure_and_limit_actual_rss.py" <<'PYRSS'
import subprocess,sys,time,os,pathlib,signal
cmd=sys.argv[1:];p=subprocess.Popen(cmd,start_new_session=True)
peak=0
while p.poll() is None:
 try:
  # This command is one fixed isolated core Lean process (GNU time/timeout
  # wrapper included); sample every child in its actual process group.
  rss=0
  for ent in pathlib.Path('/proc').iterdir():
   if not ent.name.isdigit():continue
   try:
    stat=(ent/'stat').read_text().rsplit(')',1)[1].split()
    if int(stat[2])!=p.pid:continue
    status=(ent/'status').read_text()
    q=next((line.split()[1] for line in status.splitlines() if line.startswith('VmRSS:')),None)
    rss+=int(q) if q else 0
   except (FileNotFoundError,ProcessLookupError,PermissionError,IndexError,ValueError):continue
  peak=max(peak,rss)
  if rss>2500000:
   os.killpg(p.pid,signal.SIGTERM)
   try:p.wait(timeout=5)
   except subprocess.TimeoutExpired:
    os.killpg(p.pid,signal.SIGKILL);p.wait()
   print('ACTUAL_CORE_RSS_WATCHDOG_FAIL',peak,flush=True);sys.exit(125)
 except ProcessLookupError:break
 time.sleep(.12)
rc=p.wait();print('ACTUAL_CORE_RSS_WATCHDOG_EXIT',rc,'sampled_group_peak_KiB',peak,flush=True);sys.exit(rc)
PYRSS
cd new
M=H3ExactCurrentFAIntersectsEveryRealExternalSameScopeAt931WithAllFiveNativePaidPointsPreservedDec28
cat > "$M.lean" <<'SOURCE_EOF'
import H3ExactNativeCapProofAlgebraDec28
namespace H3ExactCurrentFA931IntersectionDec28
open H3ExactNativeCapProofAlgebraDec28

def Inter (B E : Pred) : Pred := fun a b r => B a b r ∧ E a b r

/-- Restore the five exact already-paid native points separately. The final
logical theorem applies this checked helper and does not inline its finite
case proof when the stock kernel validates the external and native iff. -/
private theorem restore_all_five_paid_points_on_the_exact_original_external_scope
    (N six chart quota dual E:Pred)
    (extSub:∀ a b r,E a b r→Cap WholeA 931 a b r)
    (p94:N 13 13 94)(p267:N 22 23 267)(p122:N 15 15 122)
    (p212:N 19 21 212)(p143:N 14 19 143)
    (h:Box N (Inter (CurrentA six chart quota dual) E)) :
    Box N (Reg six chart quota dual E) := by
  intro a b r p
  by_cases h94 : (a,b,r)=(13,13,94)
  · simp only [Prod.mk.injEq] at h94
    obtain ⟨rfl,rfl,rfl⟩:=h94
    exact p94
  by_cases h267 : (a,b,r)=(22,23,267)
  · simp only [Prod.mk.injEq] at h267
    obtain ⟨rfl,rfl,rfl⟩:=h267
    exact p267
  by_cases h122 : (a,b,r)=(15,15,122)
  · simp only [Prod.mk.injEq] at h122
    obtain ⟨rfl,rfl,rfl⟩:=h122
    exact p122
  by_cases h212 : (a,b,r)=(19,21,212)
  · simp only [Prod.mk.injEq] at h212
    obtain ⟨rfl,rfl,rfl⟩:=h212
    exact p212
  by_cases h143 : (a,b,r)=(14,19,143)
  · simp only [Prod.mk.injEq] at h143
    obtain ⟨rfl,rfl,rfl⟩:=h143
    exact p143
  obtain ⟨⟨⟨⟨he,s⟩,ch⟩,qu,ca,cb⟩,du⟩:=p
  obtain ⟨⟨ha,ua,ub,ur⟩,r931⟩:=extSub a b r he
  have base:BaseA a b r:=⟨⟨ha,ua,ub,ur,h94⟩,h267⟩
  have sameReg:Reg six chart quota dual BaseA a b r:=
    ⟨⟨⟨⟨base,s⟩,ch⟩,qu,ca,cb⟩,du⟩
  have old:CurrentA six chart quota dual a b r:=
    ⟨⟨⟨sameReg,Nat.le_trans r931 (by decide : 931≤1045)⟩,h122⟩,h212,h143⟩
  exact h a b r ⟨old,he⟩

/-- The external old finite box is an actual equivalent of FA193, not just a
smaller range asserted from a report. The original native need includes every
old window/Q193/roster/G test; the four native pruning predicates are unchanged.
We keep the FULL current native scope AND the exact external scope. All five
already-paid native point theorems are supplied once; none is reproved. -/
theorem exact_current_A_iff_its_intersection_with_the_actual_original_external_931_scope_dec28
    (O N six chart quota dual E:Pred)
    (compatible:∀S,Box O S↔Box N S)
    (earlyEq:∀S,Box N S↔Box N (Early six chart S))
    (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
    (dualEq:∀S,Box N S↔Box N (Dual dual S))
    (extEq:Box O WholeA↔Box O E)
    (extSub:∀ a b r,E a b r→Cap WholeA 931 a b r)
    (p94:N 13 13 94)(p267:N 22 23 267)(p122:N 15 15 122)
    (p212:N 19 21 212)(p143:N 14 19 143) :
    Box N (CurrentA six chart quota dual) ↔
      Box N (Inter (CurrentA six chart quota dual) E) := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h
    -- Apply the three existing arbitrary-S native pruning theorems to E,
    -- where the lower bound is an actual consequence of the external box.
    have extReg : Box N E ↔ Box N (Reg six chart quota dual E) :=
      (earlyEq E).trans ((quotaEq (Early six chart E)
        (fun a b r p => (extSub a b r p.1.1).1.1)).trans
          (dualEq (Quota quota (Early six chart E))))
    have reg := restore_all_five_paid_points_on_the_exact_original_external_scope
      N six chart quota dual E extSub p94 p267 p122 p212 p143 h
    have oldAll:Box O WholeA:=extEq.mpr ((compatible E).mpr (extReg.mpr reg))
    have nativeAll:Box N WholeA:=(compatible WholeA).mp oldAll
    intro a b r p
    have oldBase:BaseA a b r:=p.1.1.1.1.1.1.1
    obtain ⟨⟨ha,ua,ub,ur,_⟩,_⟩:=oldBase
    exact nativeAll a b r ⟨ha,ua,ub,ur⟩

#print axioms exact_current_A_iff_its_intersection_with_the_actual_original_external_931_scope_dec28
end H3ExactCurrentFA931IntersectionDec28
SOURCE_EOF
cat > "Audit$M.lean" <<'AUDIT_EOF'
import H3ExactCurrentFAIntersectsEveryRealExternalSameScopeAt931WithAllFiveNativePaidPointsPreservedDec28
namespace H3ExactCurrentFA931IntersectionDec28
open H3ExactNativeCapProofAlgebraDec28

theorem audit_actual_original_exact_native_931_intersection
    (O N six chart quota dual E:Pred)
    (compatible:∀S,Box O S↔Box N S)
    (earlyEq:∀S,Box N S↔Box N (Early six chart S))
    (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
    (dualEq:∀S,Box N S↔Box N (Dual dual S))
    (extEq:Box O WholeA↔Box O E)
    (extSub:∀ a b r,E a b r→Cap WholeA 931 a b r)
    (p94:N 13 13 94)(p267:N 22 23 267)(p122:N 15 15 122)
    (p212:N 19 21 212)(p143:N 14 19 143) :
    Box N (CurrentA six chart quota dual) ↔
      Box N (fun a b r=>CurrentA six chart quota dual a b r ∧ E a b r) :=
  exact_current_A_iff_its_intersection_with_the_actual_original_external_931_scope_dec28
    O N six chart quota dual E compatible earlyEq quotaEq dualEq extEq extSub p94 p267 p122 p212 p143
#print axioms audit_actual_original_exact_native_931_intersection
end H3ExactCurrentFA931IntersectionDec28
AUDIT_EOF
printf '%s  %s\n' e577a33b6ef473d5dafa262e6aed74c91ea932787c395fcd99c4ff890ea81ff4 "$M.lean" 0dd513a869b85f7bcc54838a74146b71c1b97e62eeef9bf26269030ab0d2168b "Audit$M.lean" | sha256sum -c -
python3 "$W/measure_and_limit_actual_rss.py" /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout --foreground 60 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1 | tee strict.log
python3 "$W/measure_and_limit_actual_rss.py" /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout --foreground 60 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$M.lean" 2>&1 | tee type.log
python3 - <<'PYAUDIT'
import pathlib,re,json
for f,n in [('strict.log','H3ExactCurrentFA931IntersectionDec28.exact_current_A_iff_its_intersection_with_the_actual_original_external_931_scope_dec28'),('type.log','H3ExactCurrentFA931IntersectionDec28.audit_actual_original_exact_native_931_intersection')]:
 s=pathlib.Path(f).read_text(); assert 'sorryAx' not in s and 'error:' not in s and 'warning:' not in s
 m=re.search(re.escape("'"+n+"'")+r' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])',s,re.S);assert m,(f,s)
 axioms=[x.strip() for x in (m.group(1) or '').split(',') if x.strip()];assert set(axioms)<=set(['propext','Classical.choice','Quot.sound']),axioms
 print('EXACT_ALLOWED_AXIOMS',n,axioms)
PYAUDIT
python3 "$W/measure_and_limit_actual_rss.py" /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o K.metrics timeout --foreground 60 leanchecker -v "$M" 2>&1 | tee K.log
cp ../lean.version .
python3 - <<'PYREC'
import pathlib,hashlib,json,os
p=pathlib.Path('.')
d={'scope':'Pure 931 current A intersection split opaque helper then identical exact logical proof only. All actual original native/external predicate and proof arguments must be supplied by independent actual stock kernel validation before adoption. No new official H3 cut/input.','old_raw_sha256':'69816071364a4e813bdc44d7edccbe2b56c433084246be5a3189ec9a6d2cd243','old_recompiled':False,'capsule':os.environ['CAPSULE_ID'],'script_sha256':os.environ['CAPSULE_SHA'],'files':{q.name:{'bytes':q.stat().st_size,'sha256':hashlib.file_digest(q.open('rb'),'sha256').hexdigest()} for q in p.iterdir() if q.is_file()}}
p.joinpath('receipt.json').write_text(json.dumps(d,indent=2)+'\n')
PYREC
find . -maxdepth 1 -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS
filename=H3-Actual-Exact-Current-FA931-Native-And-External-Same-Scope-Intersection-Pure-Split-Proof-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$W/$filename" --sort=name .
b=$(stat -c %s "$W/$filename");h=$(sha256sum "$W/$filename"|cut -d' ' -f1);test "$b" -le 1048576
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$filename" "$b" "$h"
base64 -w3000 "$W/$filename"|sed 's/^/H3_ARTIFACT_CHUNK /'
printf '\nH3_ARTIFACT_END %s\n' "$h"
