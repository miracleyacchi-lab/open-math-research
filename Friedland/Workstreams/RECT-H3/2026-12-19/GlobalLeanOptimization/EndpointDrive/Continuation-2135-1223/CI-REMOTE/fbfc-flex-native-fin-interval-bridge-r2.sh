#!/usr/bin/env bash
# Exact original Fin owner cyclic flow, using actual finite root rotation and previously verified pure Init raw.
# This capsule performs no GitHub writes and proves no GridSpan or official-root cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-flex-native-fin-interval-bridge-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-fin-flow.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4
N=FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=rotate_only lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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
# Exact pure parent from independently verified remote run; never recompute it.
PURE=FBFCExactNativeCyclicFlowMinPrefixDec28R2
PURE_ARCHIVE=H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt' -o pure-parent.b64
base64 -d pure-parent.b64 > "$PURE_ARCHIVE"
printf '%s  %s\n' a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583 "$PURE_ARCHIVE" | sha256sum -c - | tee parent-raw-check.log
python3 - "$PURE_ARCHIVE" "$PURE" <<'PY' | tee -a parent-raw-check.log
from pathlib import Path
import tarfile,hashlib,sys
p,n=sys.argv[1:]
h=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(p,'r:xz') as t:
    members=t.getmembers(); assert len(members)==18
    assert len({x.name for x in members})==18 and all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in members)
    rows=[x.split('  ',1) for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
    assert len(rows)==17 and {name for _,name in rows}=={x.name for x in members}-{ 'SHA256SUMS' }
    assert all(h(t.extractfile(name).read())==sha for sha,name in rows)
    b=t.extractfile(n+'.olean').read()
    assert h(b)=='41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e'
    assert h(t.extractfile(n+'.lean').read())=='887d5a57e8c2c91f0e9e662772ad47405680019dd56e959445320f7ee2ee6f9a'
    assert 'exact_types=12; kernel=independent;' in t.extractfile('acceptance.log').read().decode()
    Path(n+'.olean').write_bytes(b)
    print('pure_parent_raw_exact='+h(b)+'; nested_members=17/17; original_source_exact; previous_independent_K_receipt')
PY
rm -- pure-parent.b64 "$PURE_ARCHIVE"
cat > actual-fin-and-two-flex-proof-pins.json <<'FLEX_PINS'
[
 {"commit":"cf85a1e5fbc17e32ff09e33c588904e26dbb741e","archive":"161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt","archive_sha":"46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce","name":"FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2","raw_sha":"f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326","source_sha":"0e5fc08617dd3e5841d85a03ed98da99dfeb22e20dbb118db4dfaee513dadb96","members":20,"sums":"SHA256SUMS","accept":"acceptance.log","marker":"exact_types=7; kernel=independent;"},
 {"commit":"3acb1cf9b84c00711bb64a8900e8ca3342fdef87","archive":"161702568550-H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt","archive_sha":"0d8772bfac75da443d877c0d2c1e16b15bdc6a1f7b4cc3693fa7c95dfe4ddc1a","name":"H3CompleteOriginalFlexCycleIntervalDec28R4","raw_sha":"7cfa29b530ba759ce94e2acb6e1645af956586b70a52c7d0ede839266a146730","source_sha":"0816498a868bbeea6c2f3f8734ff1ade98d0c01ecad42c9d2061a191f7712153","members":15,"sums":"H3CompleteOriginalFlexCycleIntervalDec28R4.SHA256SUMS","accept":"H3CompleteOriginalFlexCycleIntervalDec28R4.acceptance.log","marker":"FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted;"},
 {"commit":"f6cb5d5f172364eb619f4b781583eae2aefcc91e","archive":"161702568550-H3-FBFC-Exact-All-Owner-Flex-One-State-Linear-Checker-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt","archive_sha":"722701941d8fcb10c752e52e4263acef15c2c010d088b85665e9d0b6f47bc731","name":"H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3","raw_sha":"5ee09f4256f599897d7c22fdc41290819336ba13c20d0174dfb1082edd4df420","source_sha":"dc03381362360a8fffaf0304290daa3860ced759c1a35f6b248632059e5092f3","members":15,"sums":"H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.SHA256SUMS","accept":"H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.acceptance.log","marker":"FBFC_FLEX_SINGLE_STATE_LINEAR_CHECKER_IFF=accepted;"}
]
FLEX_PINS
python3 - <<'FETCH'|tee actual-fin-and-flex-parent.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('actual-fin-and-two-flex-proof-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and re.fullmatch(r'[0-9a-f]{64}',p['raw_sha'])
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'+p['archive']
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact already K accepted prior Fin/Flex arithmetic'}),timeout=60)as r:
  assert r.status==200;s=r.read(1200000);assert len(s)<1200000
 b=base64.b64decode(b''.join(s.split()),validate=True);assert H(b)==p['archive_sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  assert p['marker'] in t.extractfile(p['accept']).read().decode()
  n=p['name'];raw=t.extractfile(n+'.olean').read()
  assert H(raw)==p['raw_sha'] and H(t.extractfile(n+'.lean').read())==p['source_sha']
  pathlib.Path(n+'.olean').write_bytes(raw)
  if n=='FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2':
   facets=t.extractfile('mathlib-raw-pins.tsv').read();assert H(facets)=='15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5'
   pathlib.Path('mathlib-raw-pins.tsv').write_bytes(facets)
  print('ACTUAL_PREVIOUSLY_ACCEPTED_EXACT_FIN_OR_FLEX',n,len(raw),H(raw),len(rows),flush=True)
FETCH
# Fixed Mathlib and original lake manifests; only the direct Fin.Rotate cache closure.
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export LEAN_PATH="$W:$LP"
export LEAN_KERNEL_PATH="$W:$LP"
python3 - <<'PY' | tee mathlib-pin-check.log
import os,hashlib
from pathlib import Path
rows=[x.split('\t') for x in Path('mathlib-raw-pins.tsv').read_text().splitlines()]
paths=[Path(x) for x in os.environ['LEAN_PATH'].split(':')]
assert len(rows)==1692
assert sum(name.endswith('.olean') for _,_,name in rows)==564
assert sum(name.endswith('.olean.private') for _,_,name in rows)==564
assert sum(name.endswith('.olean.server') for _,_,name in rows)==564
total=0
for sha,size,name in rows:
 p=next((x/name for x in paths if (x/name).is_file()),None)
 assert p is not None,(name,'missing fixed Mathlib closure object')
 b=p.read_bytes();assert len(b)==int(size) and hashlib.sha256(b).hexdigest()==sha,(name,len(b),hashlib.sha256(b).hexdigest())
 total+=len(b)
assert total==400817624
print('fixed_mathlib_source_header_transitive_proof_facets=1692/1692; raw=564; private=564; server=564; bytes='+str(total))
PY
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


cat > "$M.lean" <<'M_EOF'
import FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
import H3CompleteOriginalFlexCycleIntervalDec28R4

namespace RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
open RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
open H3CompleteOriginalFlexCycleIntervalDec28

def extend (V:Fin n→Nat)(i:Nat):Int:= extendOwner V i

theorem extend_at (V:Fin n→Nat)(i:Fin n):extend V i.val=(V i:Int):=by
 unfold extend
 rw [extend_at_actual_owner]

def diffLo (U W Cost:Fin n→Nat)(i:Nat):Int:=extend U i-extend W i+extend Cost i
def diffHi (U W Cell:Fin n→Nat)(i:Nat):Int:=extend U i-extend W i+extend Cell i

/-- The two actual bounds on the same receiver incoming transfer, without
    forcing balanced surplus or truncating any signed difference. -/
def RealFlow (U W Cell Cost:Fin n→Nat):Prop:=
 ∃A B:Fin n→Nat,(∀i,A i+B i=U i) ∧
 ∀i, W i≤Cell i+(A i+B ((finRotate n).symm i)) ∧
     (A i+B ((finRotate n).symm i))+Cost i≤W i

theorem actual_previous_slot_index (hn:0<n)(i:Fin n):
 ((finRotate n).symm i).val+1=(if i.val=0 then n else i.val):=by
 rw [original_reverse_rotate_is_exact_canonical_predecessor]
 change (if i.val=0 then n-1 else i.val-1)+1=_
 by_cases h:i.val=0
 · simp only [if_pos h]
   omega
 · simp only [if_neg h]
   omega

theorem physical_previous_same_owner_label (hn:0<n)(x:Nat→Int)(B:Fin n→Nat)
 (wrap:x 0=x n)(hx:∀i,(B i:Int)=x (i.val+1))(i:Fin n):
 (B ((finRotate n).symm i):Int)=x i.val:=by
 rw [hx,actual_previous_slot_index hn]
 by_cases h:i.val=0
 · rw [if_pos h,h,←wrap]
 · rw [if_neg h]

theorem actual_variable_incoming_budget_iff_signed_cycle
 (hn:0<n)(U W Cell Cost:Fin n→Nat):
 RealFlow U W Cell Cost ↔ cycle (extend U) (diffLo U W Cost) (diffHi U W Cell) n:=by
 constructor
 · rintro ⟨A,B,stock,budget⟩
   let last:Fin n:=⟨n-1,by omega⟩
   let x:=fun k:Nat=>if k=0 then (B last:Int) else extend B (k-1)
   have x0:x 0=(B last:Int):=by simp [x]
   have xpos(i:Fin n):(B i:Int)=x (i.val+1):=by
     simp [x,extend_at]
   have xn:x n=(B last:Int):=by
     have h:last.val+1=n:=by dsimp [last];omega
     exact h ▸ (xpos last).symm
   have wrap:x 0=x n:=x0.trans xn.symm
   refine ⟨x,wrap,?_,?_,?_⟩
   · rw [x0]
     exact Int.natCast_nonneg _
   · rw [x0]
     change (B last:Int)≤extend U last.val
     rw [extend_at]
     have h:=stock last
     omega
   · intro i hi
     let j:Fin n:=⟨i,hi⟩
     change 0≤x (j.val+1)∧ x (j.val+1)≤extend U j.val ∧
       diffLo U W Cost j.val≤x (j.val+1)-x j.val ∧
       x (j.val+1)-x j.val≤diffHi U W Cell j.val
     rw [←xpos j,←physical_previous_same_owner_label hn x B wrap xpos j]
     simp only [diffLo,diffHi,extend_at]
     have h:=stock j
     have z:=budget j
     omega
 · rintro ⟨x,wrap,_,_,hx⟩
   let B:Fin n→Nat:=fun i=>(x (i.val+1)).toNat
   let A:Fin n→Nat:=fun i=>U i-B i
   have xpos(i:Fin n):(B i:Int)=x (i.val+1):=
     Int.toNat_of_nonneg (hx i.val i.isLt).1
   have bound(i:Fin n): B i≤U i:=by
     have z: x (i.val+1)≤extend U i.val:=(hx i.val i.isLt).2.1
     rw [extend_at] at z
     have p:=xpos i
     omega
   have stock(i:Fin n): A i+B i=U i:=Nat.sub_add_cancel (bound i)
   refine ⟨A,B,stock,?_⟩
   intro i
   have h:=hx i.val i.isLt
   change 0≤x (i.val+1)∧ x (i.val+1)≤extend U i.val ∧
     diffLo U W Cost i.val≤x (i.val+1)-x i.val ∧
     x (i.val+1)-x i.val≤diffHi U W Cell i.val at h
   rw [←xpos i,←physical_previous_same_owner_label hn x B wrap xpos i] at h
   simp only [diffLo,diffHi,extend_at] at h
   have u:=stock i
   omega

end RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
M_EOF
cat > "AuditM.lean" <<'AM_EOF'
import FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28 H3CompleteOriginalFlexCycleIntervalDec28
example (hn:0<n)(U W Cell Cost:Fin n→Nat):
 RealFlow U W Cell Cost ↔ cycle (extend U) (diffLo U W Cost) (diffHi U W Cell) n :=
 actual_variable_incoming_budget_iff_signed_cycle hn U W Cell Cost
example (hn:0<n)(i:Fin n):
 ((finRotate n).symm i).val+1=(if i.val=0 then n else i.val) :=
 actual_previous_slot_index hn i
#check @RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.extend_at
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.extend_at
#check @RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_previous_slot_index
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_previous_slot_index
#check @RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.physical_previous_same_owner_label
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.physical_previous_same_owner_label
#check @RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_signed_cycle
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_signed_cycle
AM_EOF
cat > "$N.lean" <<'N_EOF'
import FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4
import H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3
namespace RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
open H3CompleteOriginalFlexCycleIntervalDec28

theorem actual_variable_incoming_budget_iff_one_pass_bool
 (hn:0<n)(U W Cell Cost:Fin n→Nat):
 RealFlow U W Cell Cost ↔
 checkCycle (extend U) (diffLo U W Cost) (diffHi U W Cell) n=true:=by
 rw [actual_variable_incoming_budget_iff_signed_cycle hn,
   actual_linear_checker_iff_original_cycle _ _ _ n hn]

end RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
N_EOF
cat > "AuditN.lean" <<'AN_EOF'
import FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28 H3CompleteOriginalFlexCycleIntervalDec28
example (hn:0<n)(U W Cell Cost:Fin n→Nat):
 RealFlow U W Cell Cost ↔
 checkCycle (extend U) (diffLo U W Cost) (diffHi U W Cell) n=true :=
 actual_variable_incoming_budget_iff_one_pass_bool hn U W Cell Cost
#check @RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_one_pass_bool
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_one_pass_bool
AN_EOF
printf '%s  %s\n' 39b309d5ba2fda4cd51db74b8ebe671a7f5c2703074394ccd4929c881ade2b78 "$M.lean" | sha256sum -c -
printf '%s  %s\n' 0a3935aff3848eede6417c5cd5efdf0b5d2d416029643a9017c06575f8fd9bb3 "$N.lean" | sha256sum -c -
printf '%s  %s\n' e50794f27033daec5a34208f2e32abbfb3f80db20ed1053bd8572f7504af4c86 "AuditM.lean" | sha256sum -c -
printf '%s  %s\n' a66a6881af194e4a0a3fa0d6503f77172d085031ded985bb835eedbe6ea8d42e "AuditN.lean" | sha256sum -c -
T="$M"
AUD="AuditM.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.extend_at', 'RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_previous_slot_index', 'RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.physical_previous_same_owner_label', 'RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_signed_cycle'])
allow={'propext','Classical.choice','Quot.sound'}
actual={}
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.S):
 n=m.group(1)
 if n not in expected:continue
 a={x.strip() for x in (m.group(3) or '').split(',') if x.strip()}
 assert a<=allow,(n,a-allow)
 actual[n]=sorted(a)
assert set(actual)==expected,(set(actual),expected)
open(t+'.type-axioms.json','w').write(json.dumps(actual,indent=2)+'\n')
AXIOMS
/usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" 2>&1|tee "$T.kernel.log"
grep -Fx "replaying $T" "$T.kernel.log"
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then exit 5;fi
printf '%s\n' 'FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_SIGNED_CYCLE=accepted; actual_original_prev_label; strict_exact_types_std3_independent_K; actual_Flex40_core_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log actual-fin-and-two-flex-proof-pins.json actual-fin-and-flex-parent.log parent-raw-check.log mathlib-raw-pins.tsv mathlib-pin-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-Signed-Cycle-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

T="$N"
AUD="AuditN.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_budget_iff_one_pass_bool'])
allow={'propext','Classical.choice','Quot.sound'}
actual={}
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.S):
 n=m.group(1)
 if n not in expected:continue
 a={x.strip() for x in (m.group(3) or '').split(',') if x.strip()}
 assert a<=allow,(n,a-allow)
 actual[n]=sorted(a)
assert set(actual)==expected,(set(actual),expected)
open(t+'.type-axioms.json','w').write(json.dumps(actual,indent=2)+'\n')
AXIOMS
/usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" 2>&1|tee "$T.kernel.log"
grep -Fx "replaying $T" "$T.kernel.log"
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then exit 5;fi
printf '%s\n' 'FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_ONE_PASS_BOOL=accepted; exact_type_std3_independent_K; actual_Flex40_core_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log actual-fin-and-two-flex-proof-pins.json actual-fin-and-flex-parent.log parent-raw-check.log mathlib-raw-pins.tsv mathlib-pin-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-One-Pass-Bool-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

