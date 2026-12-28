#!/usr/bin/env bash
# Original finite owner four-array integral endpoint interpolation and actual Flex40 readiness.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-current-narrow-phase-and-affine-r1'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-current-narrow-phase.XXXXXXXX")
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

cat > exact-flex-core-parent-and-donor-pins.json <<'PINS_EOF'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "members": 17,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=12; kernel=independent;",
    "raw": {
      "FBFCExactNativeCyclicFlowMinPrefixDec28R2.olean": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e"
    }
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "members": 20,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=7; kernel=independent;",
    "raw": {
      "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.olean": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326"
    }
  },
  {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "file": "161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_original_core_numerical_iff=accepted;",
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f"
    }
  },
  {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "file": "161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_width_free_original_canonical_same_all_owner_packets=accepted;",
    "raw": {
      "complete-2601-proof-facets-pins.tsv": "29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c"
    }
  },
  {
    "commit": "3acb1cf9b84c00711bb64a8900e8ca3342fdef87",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "0d8772bfac75da443d877c0d2c1e16b15bdc6a1f7b4cc3693fa7c95dfe4ddc1a",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalDec28R4.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalDec28R4.acceptance.log",
    "marker": "FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalDec28R4.olean": "7cfa29b530ba759ce94e2acb6e1645af956586b70a52c7d0ede839266a146730"
    }
  },
  {
    "commit": "f6cb5d5f172364eb619f4b781583eae2aefcc91e",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-One-State-Linear-Checker-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "722701941d8fcb10c752e52e4263acef15c2c010d088b85665e9d0b6f47bc731",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.acceptance.log",
    "marker": "FBFC_FLEX_SINGLE_STATE_LINEAR_CHECKER_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.olean": "5ee09f4256f599897d7c22fdc41290819336ba13c20d0174dfb1082edd4df420"
    }
  },
  {
    "commit": "7db20065ab51e36e8a5797e48a93a0d9b954c41d",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-Signed-Cycle-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "8beb2a0c901001424bdc843e6ec9ad17a94246147c0d3339b77cbed9e5d87331",
    "members": 20,
    "sums": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.SHA256SUMS",
    "accept": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_SIGNED_CYCLE=accepted;",
    "raw": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.olean": "c082ffd4d167ea9862904df22c1d94f815ab9441001db112475e487938e44ad6"
    },
    "source": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.lean": "39b309d5ba2fda4cd51db74b8ebe671a7f5c2703074394ccd4929c881ade2b78"
    }
  },
  {
    "commit": "e55e0e3f27e8fe39f7faa1e2df77e8b5aac92bb5",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-One-Pass-Bool-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "b254c423a364c5e036e3f691d683038aecd12b5c2844611f2870e2918c01290e",
    "members": 20,
    "sums": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.SHA256SUMS",
    "accept": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_ONE_PASS_BOOL=accepted;",
    "raw": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.olean": "1ed1b9720a354c32608b4bb0027c023070446d762f974abc2f737908c5361ef3"
    },
    "source": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.lean": "0a3935aff3848eede6417c5cd5efdf0b5d2d416029643a9017c06575f8fd9bb3"
    }
  },
  {
    "commit": "aaf3642966f7d50860bac0ad0e7c3886d2b6ffbc",
    "file": "161728668778-H3-FBFC-Actual-Original-Flex40-Complete-Same-Owner-Variable-Interval-Logical-Bool-Iff-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "81adc69afc533a22c75382767bc5ba92df82aa1e4b3f3360727170f51eda56f9",
    "members": 20,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "ACTUAL_FLEX40_ORIGINAL_CORE_AND_RESERVE_EQUIVALENT_TO_COMPLETE_LOGICAL_BOOL=accepted;",
    "raw": {
      "FBFCActualExternalFlex40CoreReserveCapSelectedDec28.olean": "dc6a7bdffeba9ea69f37b76e4ef584bdbf2491b6e90ba3e534b101108764afb0",
      "ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5.olean": "81a0f52c0d1fc28fe42a1036f8bcffe15dd8da720f92f421ebcac7ddacf219a1"
    }
  },
  {
    "commit": "1242ec3c4ae935e90d491cfe355c156a76a2776b",
    "file": "161728668891-H3-FBFC-Original-Signed-Cycle-Integral-Affine-Endpoint-All-Intermediate-Owners-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "00af8607d5fc233572e8578379ddd828dff5487b715386dd2f6a908a2301222a",
    "members": 17,
    "sums": "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.SHA256SUMS",
    "accept": "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.acceptance.log",
    "marker": "FBFC_FLEX_INTEGRAL_AFFINE_PHASE_ENDPOINT_TO_ALL_INTERMEDIATE_OWNER_CYCLES=accepted;",
    "raw": {
      "H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3.olean": "784d577878300c3f7ba61a9a896be5014b84ee3d0e428cc472c85be4fec74f37"
    }
  },
  {
    "commit": "5a1028ab1c564e8f4888e4bac1444ab39aae6055",
    "file": "161696540940-H3-FBFC-Exact-Sharp-Adjacent-Degree-Floor-Ceil-Independent-Pure-Strict-Type-Independent-K-Dec28R3.tar.xz.b64.txt",
    "sha": "ba7d7a49938f1ef7c9241526a76c26a2c71226d916306043a0a70541c105d8a1",
    "members": 15,
    "sums": "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.SHA256SUMS",
    "accept": "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.acceptance.log",
    "marker": "accepted;",
    "raw": {
      "H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.olean": "2029e79f8e9171c79a29ef7eb0f91b1e2341dc30ad8a3088d9e4c8e73e6ad31a"
    }
  }
]
PINS_EOF
mkdir donors
python3 - <<'FETCH'|tee all-native-flex-original-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re,time
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('exact-flex-core-parent-and-donor-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
     assert r.status==200;q=r.read(2400000);assert len(q)<2400000
    return base64.b64decode(b''.join(q.split()),validate=True)
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(2**attempt)
 if p.get('donor'):
  pieces=[]
  for part in p['parts']:
   raw=get(part['file']);assert len(raw)==part['bytes'] and H(raw)==part['sha'];pieces.append(raw)
  b=b''.join(pieces);assert len(b)==591852
 else:b=get(p['file'])
 assert H(b)==p['sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  if 'accept' in p:assert p['marker'] in t.extractfile(p['accept']).read().decode()
  for n,h in p.get('source',{}).items():assert H(t.extractfile(n).read())==h
  if p.get('donor'):assert len(t.extractfile('Flex40.lean').read())==24877 and H(t.extractfile('Flex40.lean').read())==p['source_sha']
  for n,h in p['raw'].items():
   raw=t.extractfile(n).read();assert H(raw)==h
   if p.get('donor'):
    assert n=='Flex40.olean' and len(raw)==2250728
    pathlib.Path('donors/'+n).write_bytes(raw)
   else:pathlib.Path(n).write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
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


cat > H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.lean <<'EXACT_SOURCE_0_LEAN'
import Init
namespace H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28

/-- Exact ceil rank over a positive denominator, including perfect volume. -/
theorem original_ceil_eq_iff_two_integer_bounds {X Y R:Nat}(hy:0<Y):
 (X+Y-1)/Y=R ↔ X≤R*Y∧R*Y<X+Y:=by
 constructor
 · intro h
   have lo:R*Y≤X+Y-1:=(Nat.le_div_iff_mul_le hy).mp (by simp [h])
   have hi:X+Y-1<(R+1)*Y:=(Nat.div_lt_iff_lt_mul hy).mp (by rw[h];omega)
   rw [Nat.add_mul,Nat.one_mul] at hi
   omega
 · intro h
   apply Nat.div_eq_of_lt_le
   · omega
   · rw [Nat.add_mul,Nat.one_mul]
     omega

/-- c→c+1 increases numerator by a*b and denominator by one.
    The original rank-top test is exactly the strict second bound. -/
theorem original_next_ceil_strictly_larger_iff
 {X Y gain R:Nat}(hy:0<Y):
 R<(X+gain+Y)/(Y+1) ↔ R*(Y+1)<X+gain:=by
 have hy1:0<Y+1:=Nat.lt_of_lt_of_le hy (Nat.le_succ Y)
 constructor
 · intro h
   have q: R+1≤(X+gain+Y)/(Y+1):=by omega
   have z: (R+1)*(Y+1)≤X+gain+Y:=
     (Nat.le_div_iff_mul_le hy1).mp q
   rw [Nat.add_mul,Nat.one_mul] at z
   omega
 · intro h
   have z:(R+1)*(Y+1)≤X+gain+Y:=by
     rw [Nat.add_mul,Nat.one_mul]
     omega
   have q: R+1≤(X+gain+Y)/(Y+1):=
     (Nat.le_div_iff_mul_le hy1).mpr z
   omega

theorem original_ceil_and_rank_top_iff_exact_signed_slack_window
 {X Y gain R:Nat}(hy:0<Y):
 ((X+Y-1)/Y=R ∧ R<(X+gain+Y)/(Y+1)) ↔
 let sigma:Int:=((R*Y:Nat):Int)-(X:Int)
 0≤sigma∧sigma<Y∧sigma<(gain:Int)-R:=by
 rw [original_ceil_eq_iff_two_integer_bounds hy,original_next_ceil_strictly_larger_iff hy]
 rw [Nat.mul_add,Nat.mul_one]
 dsimp only
 omega

end H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
EXACT_SOURCE_0_LEAN
printf '%s  %s\n' '0da5a442636f6742610c3ec6d7ec350bf0efe5439bcfcf1ebb13868ab60c55a8' 'H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.lean'|sha256sum -c -
cat > AuditH3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.lean <<'EXACT_SOURCE_0_AUD'
import H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2
open H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28
example {X Y gain R:Nat}(hy:0<Y):
 ((X+Y-1)/Y=R ∧ R<(X+gain+Y)/(Y+1)) ↔
 let sigma:Int:=((R*Y:Nat):Int)-(X:Int)
 0≤sigma∧sigma<Y∧sigma<(gain:Int)-R :=
 original_ceil_and_rank_top_iff_exact_signed_slack_window hy
#check @H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_eq_iff_two_integer_bounds
#print axioms H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_eq_iff_two_integer_bounds
#check @H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_next_ceil_strictly_larger_iff
#print axioms H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_next_ceil_strictly_larger_iff
#check @H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_and_rank_top_iff_exact_signed_slack_window
#print axioms H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_and_rank_top_iff_exact_signed_slack_window
EXACT_SOURCE_0_AUD
printf '%s  %s\n' 'b3f869fa27f3963aed100dccd14168144def329f2bbc21aa35f2229f29484ba5' 'AuditH3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2.lean'|sha256sum -c -
cat > H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.lean <<'EXACT_SOURCE_1_LEAN'
import H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4

namespace H3FlexExactFixedRemainderDegreePhaseDec28

/-- The exact original floor-word owner count. On the fixed remainder
    phase u, the same owner indicator is independent of m. -/
def ownerBit (a u i:Nat):Nat:=(i+1)*u/a-i*u/a

theorem exact_owner_floor_word_is_fixed_remainder_phase (a m u i:Nat)(ha:0<a):
 (i+1)*(a*m+u)/a-i*(a*m+u)/a=m+ownerBit a u i:=by
 have shift(k:Nat):k*(a*m+u)/a=k*m+k*u/a:=by
   rw [Nat.mul_add,Nat.mul_left_comm k a m,Nat.mul_add_div ha]
 have hs:(i+1)*m=i*m+m:=by rw [Nat.add_mul,Nat.one_mul]
 have hmono:i*u/a≤(i+1)*u/a:=
   Nat.div_le_div_right (Nat.mul_le_mul_right u (by omega))
 unfold ownerBit
 rw [shift (i+1),shift i,hs]
 omega

theorem ownerBit_at_most_one (a u i:Nat)(ha:0<a)(hu:u<a):ownerBit a u i≤1:=by
 have q:=H3BroadOriginalTwoLiteScalarNoWidthDec28.floor_difference_exact_floor_ceil
      (x:=i*u)(y:=u) ha
 have huceil:(u+a-1)/a≤1:=by
   have h:(u+a-1)/a<2:=(Nat.div_lt_iff_lt_mul ha).mpr (by omega)
   omega
 have hs:(i+1)*u=i*u+u:=by rw [Nat.add_mul,Nat.one_mul]
 unfold ownerBit
 rw [hs]
 exact Nat.le_trans q.2 huceil

/-- b=2m-D, M_i=m+δ_i, M_next=m+δ_next. The original third degree,
    not an approximate width, is independent of m in this phase. -/
theorem original_degree_fixed_phase (m D δ ε:Nat)(hD:D≤m):
 (m+δ)+(m+ε)-(2*m-D)=D+δ+ε:=by omega

/-- c=a+b-2+t and original receiving complement e=c-b-d. -/
theorem original_receiving_width_fixed_phase (a b t d:Nat)(ha:4≤a):
 a+b-2+t-b-d=a-2+t-d:=by omega

/-- U=M*d is exactly affine after preserving the original integral mark. -/
theorem original_owner_supply_affine (m δ d:Nat):
 (((m+δ)*d:Nat):Int)=(d:Int)*m+(δ:Int)*d:=by
 rw [Int.natCast_mul,Int.natCast_add,Int.add_mul,Int.mul_comm (m:Int) (d:Int)]

/-- W=(b-M_recipient)*e. The original positivity of owner complement
    m≥D+δ avoids replacing Nat subtraction by an invalid signed expression. -/
theorem original_receiver_weight_affine (m D δ e:Nat)(hD:D+δ≤m):
 (((2*m-D-(m+δ))*e:Nat):Int)=(e:Int)*m-((D: Int)+δ)*e:=by
 have eq:2*m-D-(m+δ)=m-(D+δ):=by omega
 rw [eq,Int.natCast_mul,Int.ofNat_sub hD,Int.sub_mul,Int.natCast_add,
   Int.mul_comm (m:Int) (e:Int)]

/-- Actual outside recipient cells r-b-d, with r=a*m+u,
    b=2m-D and d=D+δ_next+δ_nextnext. -/
theorem original_receiver_cells_affine (a m u D δ ε:Nat)
 (ha:4≤a)(hm:1≤m)(hD:D≤m)(hδ:δ≤1)(hε:ε≤1):
 (((a*m+u)-(2*m-D)-(D+δ+ε):Nat):Int)=
 ((a:Int)-2)*m+(u:Int)-δ-ε:=by
 have h4:4*m≤a*m:=Nat.mul_le_mul_right m ha
 have room:(2*m-D)+(D+δ+ε)≤a*m+u:=by omega
 have room1:2*m-D≤a*m+u:=by omega
 have room2:D+δ+ε≤a*m+u-(2*m-D):=by omega
 have rD:D≤2*m:=by omega
 rw [Int.ofNat_sub room2,Int.ofNat_sub room1,Int.ofNat_sub rD]
 simp only [Int.natCast_add,Int.natCast_mul,Int.sub_mul]
 omega

/-- Actual reserved donor marks and permutation cost. e and p=max degree
    are fixed in this phase; no independent receiver coefficient is used. -/
theorem original_receiver_cost_affine (m δ ε e p:Nat):
 ((((m+δ)+(m+ε)+(e-1)*p):Nat):Int)=
 2*(m:Int)+(δ:Int)+ε+((e-1:Nat):Int)*p:=by
 simp only [Int.natCast_add,Int.natCast_mul]
 omega

end H3FlexExactFixedRemainderDegreePhaseDec28
EXACT_SOURCE_1_LEAN
printf '%s  %s\n' 'e55d59df635f2b7dc8c1f744789e661a313eeb2ef2c56ccba7954723312b3041' 'H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.lean'|sha256sum -c -
cat > AuditH3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.lean <<'EXACT_SOURCE_1_AUD'
import H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28
open H3FlexExactFixedRemainderDegreePhaseDec28
example (a m u i:Nat)(ha:0<a):
 (i+1)*(a*m+u)/a-i*(a*m+u)/a=m+ownerBit a u i :=
 exact_owner_floor_word_is_fixed_remainder_phase a m u i ha
example (a m u D δ ε:Nat)(ha:4≤a)(hm:1≤m)(hD:D≤m)(hδ:δ≤1)(hε:ε≤1):
 (((a*m+u)-(2*m-D)-(D+δ+ε):Nat):Int)=
 ((a:Int)-2)*m+(u:Int)-δ-ε :=
 original_receiver_cells_affine a m u D δ ε ha hm hD hδ hε
#check @H3FlexExactFixedRemainderDegreePhaseDec28.exact_owner_floor_word_is_fixed_remainder_phase
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.exact_owner_floor_word_is_fixed_remainder_phase
#check @H3FlexExactFixedRemainderDegreePhaseDec28.ownerBit_at_most_one
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.ownerBit_at_most_one
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_degree_fixed_phase
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_degree_fixed_phase
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_receiving_width_fixed_phase
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_receiving_width_fixed_phase
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_owner_supply_affine
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_owner_supply_affine
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_weight_affine
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_weight_affine
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cells_affine
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cells_affine
#check @H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cost_affine
#print axioms H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cost_affine
EXACT_SOURCE_1_AUD
printf '%s  %s\n' 'af3dccfa889c763c1660d0d39a5bc460537ba9571fc99f6c028b5e643fd7b222' 'AuditH3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28.lean'|sha256sum -c -
cat > H3OriginalRankTopPhaseAffineNumericWindowDec28R5.lean <<'EXACT_SOURCE_2_LEAN'
import Mathlib.Tactic.Ring

namespace H3OriginalRankTopPhaseAffineNumericWindowDec28

/-- Fixed first axis a, offset t, degree phase D and remainder u.
    All expressions are signed to avoid silently truncating subtractions. -/
def phaseB (D m:Int):Int:=2*m-D
def phaseC (a t D m:Int):Int:=2*m+a-D-2+t
def phaseR (a u m:Int):Int:=a*m+u
def denomSlopeOffset (a t D:Int):Int:=2*a-2*D-4+t
def slackSlope (a t D u:Int):Int:=a*(2*D-t)+4*u
def slackOffset (a t D u:Int):Int:=u*(2*a-2*D-4+t)+a*D*(a-D-2+t)
def deficitOffset (a D u:Int):Int:= -a*D-u
def phaseDenom (a t D m:Int):Int:=4*m+denomSlopeOffset a t D
def phaseSlack (a t D u m:Int):Int:=slackSlope a t D u*m+slackOffset a t D u
def phaseDeficit (a D u m:Int):Int:=a*m+deficitOffset a D u

theorem phase_exact_original_denominator (a t D m:Int):
 a+phaseB D m+phaseC a t D m-2=phaseDenom a t D m:=by
 unfold phaseB phaseC phaseDenom denomSlopeOffset
 ring

theorem phase_exact_original_signed_slack (a t D u m:Int):
 phaseR a u m*phaseDenom a t D m-a*phaseB D m*phaseC a t D m=
 phaseSlack a t D u m:=by
 unfold phaseR phaseDenom phaseB phaseC phaseSlack denomSlopeOffset slackSlope slackOffset
 ring

theorem phase_exact_original_deficit (a D u m:Int):
 a*phaseB D m-phaseR a u m=phaseDeficit a D u m:=by
 unfold phaseB phaseR phaseDeficit deficitOffset
 ring

theorem affine_nonnegative_between {s k m0 m m1:Int}
 (lo:m0≤m)(hi:m≤m1)(h0:0≤s*m0+k)(h1:0≤s*m1+k):
 0≤s*m+k:=by
 by_cases hs:0≤s
 · have q:=Int.mul_le_mul_of_nonneg_left lo hs
   omega
 · have hsn:s≤0:=by omega
   have q:=Int.mul_le_mul_of_nonpos_left hsn hi
   omega

theorem affine_positive_between {s k m0 m m1:Int}
 (lo:m0≤m)(hi:m≤m1)(h0:0<s*m0+k)(h1:0<s*m1+k):
 0<s*m+k:=by
 by_cases hs:0≤s
 · have q:=Int.mul_le_mul_of_nonneg_left lo hs
   omega
 · have hsn:s≤0:=by omega
   have q:=Int.mul_le_mul_of_nonpos_left hsn hi
   omega

/-- Linearized exact numerical conditions for the original rank-top
    slack window, including E>3b. Box/strict endpoint guards follow from the
    same affine inequalities, not from this numerical condition alone. -/
def PhaseRankCore (a t D u m:Int):Prop:=
 0≤phaseSlack a t D u m∧0<phaseDenom a t D m∧
 0<(4-slackSlope a t D u)*m+(denomSlopeOffset a t D-slackOffset a t D u)∧
 0<(a-slackSlope a t D u)*m+(deficitOffset a D u-slackOffset a t D u)∧
 0<(a-6)*m+(deficitOffset a D u+3*D)

theorem phase_rank_core_iff_actual_slack_deficit (a t D u m:Int):
 PhaseRankCore a t D u m ↔
 0≤phaseSlack a t D u m∧0<phaseDenom a t D m∧
 phaseSlack a t D u m<phaseDenom a t D m∧
 phaseSlack a t D u m<phaseDeficit a D u m∧3*phaseB D m<phaseDeficit a D u m:=by
 have e1:(4-slackSlope a t D u)*m+(denomSlopeOffset a t D-slackOffset a t D u)=
     phaseDenom a t D m-phaseSlack a t D u m:=by
   unfold phaseDenom phaseSlack
   ring
 have e2:(a-slackSlope a t D u)*m+(deficitOffset a D u-slackOffset a t D u)=
     phaseDeficit a D u m-phaseSlack a t D u m:=by
   unfold phaseDeficit phaseSlack
   ring
 have e3:(a-6)*m+(deficitOffset a D u+3*D)=phaseDeficit a D u m-3*phaseB D m:=by
   unfold phaseDeficit phaseB
   ring
 unfold PhaseRankCore
 rw [e1,e2,e3]
 omega

theorem true_phase_rank_core_between_endpoints {a t D u m0 m m1:Int}
 (lo:m0≤m)(hi:m≤m1)(h0:PhaseRankCore a t D u m0)(h1:PhaseRankCore a t D u m1):
 PhaseRankCore a t D u m:=by
 unfold PhaseRankCore phaseSlack phaseDenom at h0 h1 ⊢
 exact ⟨affine_nonnegative_between lo hi h0.1 h1.1,
   affine_positive_between lo hi h0.2.1 h1.2.1,
   affine_positive_between lo hi h0.2.2.1 h1.2.2.1,
   affine_positive_between lo hi h0.2.2.2.1 h1.2.2.2.1,
   affine_positive_between lo hi h0.2.2.2.2 h1.2.2.2.2⟩


/-- Exact strict dimension inequality expression in the fixed phase. -/
theorem phase_original_strict_upper_difference_affine (a t D m:Int):
 (a-1)*(phaseB D m-1)-phaseC a t D m=
 (2*a-4)*m-(a-1)*(D+1)-a+D+2-t:=by
 unfold phaseB phaseC
 ring

/-- Numeric part of the original finite C box and rank-top, no assertion
    about the separately retained W193/Q193/roster/G nonhits. -/
def FCNumericPhase (a t D u m:Int):Prop:=
 25≤a∧a≤47∧5≤t∧0≤D∧0≤u∧u<a∧D+1≤m∧
 4*a≤phaseB D m∧phaseB D m<400*a∧phaseB D m≤18799∧
 0<phaseR a u m∧phaseR a u m≤827155∧
 a≤phaseB D m∧phaseB D m<phaseC a t D m∧
 phaseC a t D m<(a-1)*(phaseB D m-1)∧
 PhaseRankCore a t D u m

/-- The true numerical FC phase is an integer interval. Original historical
    nonhit guards are *not* inferred from these numerical endpoints. -/
theorem true_FC_numeric_phase_between_endpoints {a t D u m0 m m1:Int}
 (lo:m0≤m)(hi:m≤m1)(p0:FCNumericPhase a t D u m0)(p1:FCNumericPhase a t D u m1):
 FCNumericPhase a t D u m:=by
 unfold FCNumericPhase at p0 p1 ⊢
 rcases p0 with ⟨a0,a1,t0,D0,u0,u1,hm0,b0,_,_,r0,_,ord0,ord1,upper0,rank0⟩
 rcases p1 with ⟨_,_,_,_,_,_,_,_,B1,B2,_,R1,_,_,upper1,rank1⟩
 have am0:a*m0≤a*m:=Int.mul_le_mul_of_nonneg_left lo (by omega)
 have am1:a*m≤a*m1:=Int.mul_le_mul_of_nonneg_left hi (by omega)
 have strict0:0<(2*a-4)*m0-(a-1)*(D+1)-a+D+2-t:=by
   rw [←phase_original_strict_upper_difference_affine]
   omega
 have strict1:0<(2*a-4)*m1-(a-1)*(D+1)-a+D+2-t:=by
   rw [←phase_original_strict_upper_difference_affine]
   omega
 have aff (x:Int):
   (2*a-4)*x-(a-1)*(D+1)-a+D+2-t=
   (2*a-4)*x+ (-(a-1)*(D+1)-a+D+2-t):=by ring
 rw [aff m0] at strict0
 rw [aff m1] at strict1
 have strictMid:=affine_positive_between lo hi strict0 strict1
 rw [←aff m,←phase_original_strict_upper_difference_affine] at strictMid
 change 4*a≤2*m0-D at b0
 change 2*m1-D<400*a at B1
 change 2*m1-D≤18799 at B2
 change 0<a*m0+u at r0
 change a*m1+u≤827155 at R1
 change a≤2*m0-D at ord0
 change 2*m0-D<2*m0+a-D-2+t at ord1
 refine ⟨a0,a1,t0,D0,u0,u1,by omega,?_,?_,?_,?_,?_,?_,?_,?_,
   true_phase_rank_core_between_endpoints lo hi rank0 rank1⟩
 · change 4*a≤2*m-D
   omega
 · change 2*m-D<400*a
   omega
 · change 2*m-D≤18799
   omega
 · change 0<a*m+u
   omega
 · change a*m+u≤827155
   omega
 · change a≤2*m-D
   omega
 · change 2*m-D<2*m+a-D-2+t
   omega
 · exact Int.lt_of_sub_pos strictMid

end H3OriginalRankTopPhaseAffineNumericWindowDec28
EXACT_SOURCE_2_LEAN
printf '%s  %s\n' '25e2e2dea17d2c490e1ed0867c8c9eee8f6da478e0ccf7e0aef38b90969eaf2d' 'H3OriginalRankTopPhaseAffineNumericWindowDec28R5.lean'|sha256sum -c -
cat > AuditH3OriginalRankTopPhaseAffineNumericWindowDec28R5.lean <<'EXACT_SOURCE_2_AUD'
import H3OriginalRankTopPhaseAffineNumericWindowDec28R5
open H3OriginalRankTopPhaseAffineNumericWindowDec28
example (a t D u m:Int):
 phaseR a u m*phaseDenom a t D m-a*phaseB D m*phaseC a t D m=
 phaseSlack a t D u m:=phase_exact_original_signed_slack a t D u m
example {a t D u m0 m m1:Int}
 (lo:m0≤m)(hi:m≤m1)(p0:FCNumericPhase a t D u m0)(p1:FCNumericPhase a t D u m1):
 FCNumericPhase a t D u m:=true_FC_numeric_phase_between_endpoints lo hi p0 p1
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_denominator
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_denominator
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_signed_slack
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_signed_slack
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_deficit
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_deficit
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_nonnegative_between
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_nonnegative_between
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_positive_between
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_positive_between
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_rank_core_iff_actual_slack_deficit
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_rank_core_iff_actual_slack_deficit
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.true_phase_rank_core_between_endpoints
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.true_phase_rank_core_between_endpoints
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_original_strict_upper_difference_affine
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_original_strict_upper_difference_affine
#check @H3OriginalRankTopPhaseAffineNumericWindowDec28.true_FC_numeric_phase_between_endpoints
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.true_FC_numeric_phase_between_endpoints
EXACT_SOURCE_2_AUD
printf '%s  %s\n' 'd279ae4d5e5331f5b204bb2092c62b568079c3ea65db787adce442fa8e819792' 'AuditH3OriginalRankTopPhaseAffineNumericWindowDec28R5.lean'|sha256sum -c -
cat > H3ExactIntegerAffineWindowSolverDec28R2.lean <<'EXACT_SOURCE_3_LEAN'
import Init
namespace H3ExactIntegerAffineWindowSolverDec28

structure Window where
 lo : Int
 hi : Int

structure Constraint where
 slope : Int
 offset : Int
 required : Int

def contains (r:Window)(m:Int):Prop:=r.lo≤m∧m≤r.hi
def satisfies (q:Constraint)(m:Int):Prop:=q.required≤q.slope*m+q.offset

/-- Exact integer bound of one signed affine inequality.
    Positive slope gives ceil((required-offset)/slope) using Euclidean
    division of its negation; negative slope gives an upper bound. -/
def tighten (r:Window)(q:Constraint):Window:=
 if 0<q.slope then
  ⟨max r.lo (-((q.offset-q.required)/q.slope)),r.hi⟩
 else if q.slope<0 then
  ⟨r.lo,min r.hi ((q.offset-q.required)/(-q.slope))⟩
 else if q.required≤q.offset then r else ⟨1,0⟩

theorem positive_slope_exact_integer_lower {s k v m:Int}(h:0<s):
 -((k-v)/s)≤m ↔ v≤s*m+k:=by
 have eq:(-m)*s=-(s*m):=by rw [Int.neg_mul,Int.mul_comm m s]
 constructor
 · intro h0
   have h1:-m≤(k-v)/s:=by omega
   have h2: (-m)*s≤k-v:=(Int.le_ediv_iff_mul_le h).mp h1
   rw [eq] at h2
   omega
 · intro h0
   have h1:(-m)*s≤k-v:=by rw [eq];omega
   have h2:-m≤(k-v)/s:=(Int.le_ediv_iff_mul_le h).mpr h1
   omega

theorem negative_slope_exact_integer_upper {s k v m:Int}(h:s<0):
 m≤(k-v)/(-s) ↔ v≤s*m+k:=by
 have hp:0< -s:=by omega
 have eq:m*(-s)=-(s*m):=by rw [Int.mul_neg,Int.mul_comm m s]
 constructor
 · intro h0
   have h1:m*(-s)≤k-v:=(Int.le_ediv_iff_mul_le hp).mp h0
   rw [eq] at h1
   omega
 · intro h0
   have h1:m*(-s)≤k-v:=by rw [eq];omega
   exact (Int.le_ediv_iff_mul_le hp).mpr h1

theorem tighten_contains_exactly (r:Window)(q:Constraint)(m:Int):
 contains (tighten r q) m↔contains r m∧satisfies q m:=by
 unfold tighten contains satisfies
 by_cases hp:0<q.slope
 · rw [if_pos hp]
   dsimp only
   have eq:=positive_slope_exact_integer_lower
      (s:=q.slope)(k:=q.offset)(v:=q.required)(m:=m) hp
   constructor
   · intro h
     exact ⟨⟨by have :=h.1;omega,h.2⟩,eq.mp (by have :=h.1;omega)⟩
   · intro h
     have z:=eq.mpr h.2
     exact ⟨by have :=h.1.1;omega,h.1.2⟩
 · rw [if_neg hp]
   by_cases hn:q.slope<0
   · rw [if_pos hn]
     dsimp only
     have eq:=negative_slope_exact_integer_upper
        (s:=q.slope)(k:=q.offset)(v:=q.required)(m:=m) hn
     constructor
     · intro h
       exact ⟨⟨h.1,by have :=h.2;omega⟩,eq.mp (by have :=h.2;omega)⟩
     · intro h
       have z:=eq.mpr h.2
       exact ⟨h.1.1,by have :=h.1.2;omega⟩
   · rw [if_neg hn]
     have hs:q.slope=0:=by omega
     by_cases hv:q.required≤q.offset
     · rw [if_pos hv,hs,Int.zero_mul,Int.zero_add]
       exact ⟨fun h=>⟨h,hv⟩,fun h=>h.1⟩
     · rw [if_neg hv,hs,Int.zero_mul,Int.zero_add]
       dsimp only
       omega

def tightenAll : Window → List Constraint → Window
 | r,[]=>r
 | r,q::qs=>tightenAll (tighten r q) qs

theorem tighten_all_contains_exactly (r:Window)(qs:List Constraint)(m:Int):
 contains (tightenAll r qs) m↔contains r m∧∀q∈qs,satisfies q m:=by
 induction qs generalizing r with
 | nil=>simp [tightenAll]
 | cons q qs ih=>
   rw [tightenAll,ih,tighten_contains_exactly]
   constructor
   · rintro ⟨⟨mr,mq⟩,rest⟩
     refine ⟨mr,?_⟩
     intro z hz
     rcases List.mem_cons.mp hz with e|h
     · subst z
       exact mq
     · exact rest z h
   · intro h
     exact ⟨⟨h.1,h.2 q (List.mem_cons_self)⟩,
       fun z hz=>h.2 z (List.mem_cons_of_mem q hz)⟩

theorem window_nonempty_iff (r:Window):
 (∃m:Int,contains r m)↔r.lo≤r.hi:=by
 constructor
 · rintro ⟨m,h⟩
   exact Int.le_trans h.1 h.2
 · intro h
   exact ⟨r.lo,Int.le_refl _,h⟩

end H3ExactIntegerAffineWindowSolverDec28
EXACT_SOURCE_3_LEAN
printf '%s  %s\n' '696bd3f7b4a27630dfd5ac8a6b8d47dfadb868904209c86cdbce6df645364d3e' 'H3ExactIntegerAffineWindowSolverDec28R2.lean'|sha256sum -c -
cat > AuditH3ExactIntegerAffineWindowSolverDec28R2.lean <<'EXACT_SOURCE_3_AUD'
import H3ExactIntegerAffineWindowSolverDec28R2
open H3ExactIntegerAffineWindowSolverDec28
example (r:Window)(qs:List Constraint)(m:Int):
 contains (tightenAll r qs) m↔contains r m∧∀q∈qs,satisfies q m:=
 tighten_all_contains_exactly r qs m
example (r:Window):(∃m:Int,contains r m)↔r.lo≤r.hi:=window_nonempty_iff r
#print axioms H3ExactIntegerAffineWindowSolverDec28.positive_slope_exact_integer_lower
#print axioms H3ExactIntegerAffineWindowSolverDec28.negative_slope_exact_integer_upper
#print axioms H3ExactIntegerAffineWindowSolverDec28.tighten_contains_exactly
#print axioms H3ExactIntegerAffineWindowSolverDec28.tighten_all_contains_exactly
#print axioms H3ExactIntegerAffineWindowSolverDec28.window_nonempty_iff
EXACT_SOURCE_3_AUD
printf '%s  %s\n' 'ad5490b42d8098b8bb700ac990e7ae22edcfda0d05ac56703af8ebfb003127cf' 'AuditH3ExactIntegerAffineWindowSolverDec28R2.lean'|sha256sum -c -
cat > H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28.lean <<'EXACT_SOURCE_4_LEAN'
import H3ExactIntegerAffineWindowSolverDec28R2
import H3OriginalRankTopPhaseAffineNumericWindowDec28R5
namespace H3OriginalRankTopPhaseAffineNumericWindowDec28
open H3ExactIntegerAffineWindowSolverDec28

/-- Numeric part of the *currently genuine* FC port after the accepted
    widths751 and rank25116 reduction. The previously paid wide region and
    all separate original nonhit/physical guards are not re-enumerated. -/
def CurrentFCNumericPhase (a t D u m:Int):Prop:=
 FCNumericPhase a t D u m∧phaseB D m<16*a∧phaseB D m≤751∧phaseR a u m≤25116

/-- No b≥120 restriction: retain the true small 100..119 widths as well.
    This exact solver is for the narrow genuine residual, not old massive FC. -/
def currentFCPhaseConstraints (a t D u:Int):List Constraint:=
 [⟨2,-D,4*a⟩,
  ⟨-2,D+16*a-1,0⟩,
  ⟨-2,D+751,0⟩,
  ⟨-a,25116-u,0⟩,
  ⟨4,denomSlopeOffset a t D,1⟩,
  ⟨slackSlope a t D u,slackOffset a t D u,0⟩,
  ⟨4-slackSlope a t D u,denomSlopeOffset a t D-slackOffset a t D u,1⟩,
  ⟨a-slackSlope a t D u,deficitOffset a D u-slackOffset a t D u,1⟩,
  ⟨a-6,deficitOffset a D u+3*D,1⟩,
  ⟨2*a-4,-(a-1)*(D+1)-a+D+2-t,1⟩]

def exactCurrentFCPhaseWindow (a t D u:Int):Window:=
 tightenAll ⟨D+1,25116⟩ (currentFCPhaseConstraints a t D u)

/-- All true numeric middle points of the currently bounded FC phase, and
    only those, belong to this exact finite integer interval. -/
theorem exact_current_FC_phase_window_iff_narrow_numeric_guards
 (a t D u m:Int)
 (ha:25≤a)(hamax:a≤47)(ht:5≤t)(hD:0≤D)(hu:0≤u)(humax:u<a):
 contains (exactCurrentFCPhaseWindow a t D u) m↔CurrentFCNumericPhase a t D u m:=by
 unfold exactCurrentFCPhaseWindow
 rw [tighten_all_contains_exactly]
 simp only [contains,currentFCPhaseConstraints,List.forall_mem_cons,List.forall_mem_nil,and_true,satisfies,
   Int.neg_mul]
 constructor
 · rintro ⟨⟨mlo,_⟩,b4,b16,bcap,rcap,den,slack,dencap,top,E,strict⟩
   have hm:0<m:=by omega
   have am:0<a*m:=Int.mul_pos (by omega) hm
   have rpos:0<phaseR a u m:=by unfold phaseR;omega
   have sr:phaseC a t D m<(a-1)*(phaseB D m-1):=by
     apply Int.lt_of_sub_pos
     rw [phase_original_strict_upper_difference_affine]
     omega
   have rank:PhaseRankCore a t D u m:=by
     unfold PhaseRankCore phaseSlack phaseDenom
     exact ⟨slack,by omega,by omega,by omega,by omega⟩
   have B4:4*a≤phaseB D m:=by unfold phaseB;omega
   have B16:phaseB D m<16*a:=by unfold phaseB;omega
   have B751:phaseB D m≤751:=by unfold phaseB;omega
   have R25116:phaseR a u m≤25116:=by unfold phaseR;omega
   refine ⟨⟨ha,hamax,ht,hD,hu,humax,mlo,B4,by omega,by omega,rpos,by omega,
       by omega,?_,sr,rank⟩,B16,B751,R25116⟩
   unfold phaseB phaseC
   omega
 · rintro ⟨⟨_,_,_,_,_,_,mlo,b4,_,_,_,_,_,_,sr,rank⟩,b16,b751,r25116⟩
   have hm:0≤m:=by omega
   have am:m≤a*m:=by
     have h:=Int.mul_le_mul_of_nonneg_right (by omega:1≤a) hm
     simpa only [Int.one_mul] using h
   have mhi:m≤25116:=by unfold phaseR at r25116;omega
   change 4*a≤2*m-D at b4
   change 2*m-D<16*a at b16
   change 2*m-D≤751 at b751
   change a*m+u≤25116 at r25116
   have sr0:=Int.sub_pos_of_lt sr
   rw [phase_original_strict_upper_difference_affine] at sr0
   unfold PhaseRankCore phaseSlack phaseDenom at rank
   rcases rank with ⟨slack,den,dencap,top,E⟩
   exact ⟨⟨mlo,mhi⟩,by omega,by omega,by omega,by omega,
     by omega,slack,by omega,by omega,by omega,by omega⟩

end H3OriginalRankTopPhaseAffineNumericWindowDec28
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_current_FC_phase_window_iff_narrow_numeric_guards
EXACT_SOURCE_4_LEAN
printf '%s  %s\n' '30effb328c85df569b808abcfce866cfe7540f8d0c34f1a51df86da63c64da29' 'H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28.lean'|sha256sum -c -
cat > AuditH3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28.lean <<'EXACT_SOURCE_4_AUD'
import H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28
open H3OriginalRankTopPhaseAffineNumericWindowDec28 H3ExactIntegerAffineWindowSolverDec28
example (a t D u m:Int)
 (ha:25≤a)(hamax:a≤47)(ht:5≤t)(hD:0≤D)(hu:0≤u)(humax:u<a):
 contains (exactCurrentFCPhaseWindow a t D u) m↔CurrentFCNumericPhase a t D u m:=
 exact_current_FC_phase_window_iff_narrow_numeric_guards a t D u m ha hamax ht hD hu humax
#print axioms H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_current_FC_phase_window_iff_narrow_numeric_guards
EXACT_SOURCE_4_AUD
printf '%s  %s\n' '0a8bddac1aa48609915ceb56769699011a3a6108d560ea785965e46727a0fe67' 'AuditH3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28.lean'|sha256sum -c -
cat > ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean <<'EXACT_SOURCE_5_LEAN'
import FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4
import H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R3

namespace RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
open H3CompleteOriginalFlexCycleIntervalDec28
open RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2

/-- The original finite owner extension preserves the same integral affine
    weights, including the actual zero entries beyond the owner index set. -/
theorem exact_extend_of_same_owner_integral_affine_values
 {n:Nat}(V0 V1 V:Fin n→Nat)(w0 w1:Int)
 (h:∀i,(V i:Int)*(w0+w1)=w0*(V0 i:Int)+w1*(V1 i:Int))(j:Nat):
 extend V j*(w0+w1)=w0*extend V0 j+w1*extend V1 j:=by
 by_cases hj:j<n
 · let i:Fin n:=⟨j,hj⟩
   change extend V i.val*(w0+w1)=w0*extend V0 i.val+w1*extend V1 i.val
   simp only [extend_at]
   exact h i
 · simp [extend,extendOwner,hj]

/-- All four real finite-owner arrays may vary, but they use one shared pair
    of endpoint weights, identical cyclic owner labels, and a single floor
    of the entire circulation. Thus no independently rounded seat/arm occurs. -/
theorem actual_variable_incoming_flow_integral_interpolation
 {n:Nat}(hn:0<n)
 (U0 W0 Cell0 Cost0 U1 W1 Cell1 Cost1 U W Cell Cost:Fin n→Nat)
 (w0 w1:Int)(hw0:0≤w0)(hw1:0≤w1)(hp:0<w0+w1)
 (hu:∀i,(U i:Int)*(w0+w1)=w0*(U0 i:Int)+w1*(U1 i:Int))
 (hw:∀i,(W i:Int)*(w0+w1)=w0*(W0 i:Int)+w1*(W1 i:Int))
 (hc:∀i,(Cell i:Int)*(w0+w1)=w0*(Cell0 i:Int)+w1*(Cell1 i:Int))
 (hk:∀i,(Cost i:Int)*(w0+w1)=w0*(Cost0 i:Int)+w1*(Cost1 i:Int))
 (h0:RealFlow U0 W0 Cell0 Cost0)(h1:RealFlow U1 W1 Cell1 Cost1):
 RealFlow U W Cell Cost:=by
 have e0:cycle (extend U0) (diffLo U0 W0 Cost0) (diffHi U0 W0 Cell0) n:=
   (actual_variable_incoming_budget_iff_signed_cycle hn U0 W0 Cell0 Cost0).mp h0
 have e1:cycle (extend U1) (diffLo U1 W1 Cost1) (diffHi U1 W1 Cell1) n:=
   (actual_variable_incoming_budget_iff_signed_cycle hn U1 W1 Cell1 Cost1).mp h1
 have eu:=exact_extend_of_same_owner_integral_affine_values U0 U1 U w0 w1 hu
 have ew:=exact_extend_of_same_owner_integral_affine_values W0 W1 W w0 w1 hw
 have ec:=exact_extend_of_same_owner_integral_affine_values Cell0 Cell1 Cell w0 w1 hc
 have ek:=exact_extend_of_same_owner_integral_affine_values Cost0 Cost1 Cost w0 w1 hk
 have low(i:Nat):diffLo U W Cost i*(w0+w1)=
     w0*diffLo U0 W0 Cost0 i+w1*diffLo U1 W1 Cost1 i:=by
   simp only [diffLo,Int.add_mul,Int.sub_mul,eu i,ew i,ek i,Int.mul_add,Int.mul_sub]
   omega
 have high(i:Nat):diffHi U W Cell i*(w0+w1)=
     w0*diffHi U0 W0 Cell0 i+w1*diffHi U1 W1 Cell1 i:=by
   simp only [diffHi,Int.add_mul,Int.sub_mul,eu i,ew i,ec i,Int.mul_add,Int.mul_sub]
   omega
 have e:=original_signed_cycle_integral_interpolation n
   (extend U0) (diffLo U0 W0 Cost0) (diffHi U0 W0 Cell0)
   (extend U1) (diffLo U1 W1 Cost1) (diffHi U1 W1 Cell1)
   (extend U) (diffLo U W Cost) (diffHi U W Cell)
   w0 w1 hw0 hw1 hp eu low high e0 e1
 exact (actual_variable_incoming_budget_iff_signed_cycle hn U W Cell Cost).mpr e

end RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.exact_extend_of_same_owner_integral_affine_values
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_flow_integral_interpolation
EXACT_SOURCE_5_LEAN
printf '%s  %s\n' '7306240faac6e1e1078e075faf185e69072104fac83cad1f719b4e4937c08be3' 'ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean'|sha256sum -c -
cat > AuditActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean <<'EXACT_SOURCE_5_AUD'
import ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28
namespace RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28

example {n:Nat}(V0 V1 V:Fin n→Nat)(w0 w1:Int)
 (h:∀i,(V i:Int)*(w0+w1)=w0*(V0 i:Int)+w1*(V1 i:Int))(j:Nat):
 extend V j*(w0+w1)=w0*extend V0 j+w1*extend V1 j :=
 exact_extend_of_same_owner_integral_affine_values V0 V1 V w0 w1 h j

example {n:Nat}(hn:0<n)
 (U0 W0 Cell0 Cost0 U1 W1 Cell1 Cost1 U W Cell Cost:Fin n→Nat)
 (w0 w1:Int)(hw0:0≤w0)(hw1:0≤w1)(hp:0<w0+w1)
 (hu:∀i,(U i:Int)*(w0+w1)=w0*(U0 i:Int)+w1*(U1 i:Int))
 (hw:∀i,(W i:Int)*(w0+w1)=w0*(W0 i:Int)+w1*(W1 i:Int))
 (hc:∀i,(Cell i:Int)*(w0+w1)=w0*(Cell0 i:Int)+w1*(Cell1 i:Int))
 (hk:∀i,(Cost i:Int)*(w0+w1)=w0*(Cost0 i:Int)+w1*(Cost1 i:Int))
 (h0:RealFlow U0 W0 Cell0 Cost0)(h1:RealFlow U1 W1 Cell1 Cost1):
 RealFlow U W Cell Cost:=
 actual_variable_incoming_flow_integral_interpolation hn U0 W0 Cell0 Cost0 U1 W1 Cell1 Cost1 U W Cell Cost
   w0 w1 hw0 hw1 hp hu hw hc hk h0 h1

end RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.exact_extend_of_same_owner_integral_affine_values
#print axioms RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_flow_integral_interpolation
EXACT_SOURCE_5_AUD
printf '%s  %s\n' '8dcc830cc08caa895a3dab6621f0abdc163a575d09d900171dd2f5c04af66948' 'AuditActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean'|sha256sum -c -
cat > ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean <<'EXACT_SOURCE_6_LEAN'
import ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28
import ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5

open RectangularH3 RectangularH3.Backwards107
open H3CompleteOriginalFlexCycleIntervalDec28
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28

namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- Exact original non-flow terms of the actual physical Flex readiness.
    The middle-point scope/rank/seat obligations are not discarded. -/
def ActualFlex40ExactNonflowGuardsDec28 (a b t:Nat):Prop:=
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧
 b≤2*m∧m+1≤b∧
 ∀g,(0<d g∧3*d g+2≤M g)∧1≤c-b-d ((finRotate a).symm g)

/-- For one fixed ordered original owner set, every actual native Flex middle
    point with the unchanged nonflow guards and four true same-owner affine
    identities has the original ready certificate from the two endpoints. -/
theorem actual_Flex40_ready_from_two_actual_affine_endpoint_flows
 (a b0 b b1 t:Nat)(w0 w1:Int)(hw0:0≤w0)(hw1:0≤w1)(hp:0<w0+w1)
 (hu:∀i,(actualFlexSupplyDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexSupplyDec28 a b0 t i:Int)+w1*(actualFlexSupplyDec28 a b1 t i:Int))
 (hw:∀i,(actualFlexReceiverWeightDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverWeightDec28 a b0 t i:Int)+w1*(actualFlexReceiverWeightDec28 a b1 t i:Int))
 (hc:∀i,(actualFlexReceiverCellDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverCellDec28 a b0 t i:Int)+w1*(actualFlexReceiverCellDec28 a b1 t i:Int))
 (hk:∀i,(actualFlexReceiverCostDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverCostDec28 a b0 t i:Int)+w1*(actualFlexReceiverCostDec28 a b1 t i:Int))
 (g:ActualFlex40ExactNonflowGuardsDec28 a b t)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a b0 t)
 (h1:ActualFlex40CompleteIntervalReadyDec28 a b1 t):
 ActualFlex40CompleteIntervalReadyDec28 a b t:=by
 unfold ActualFlex40ExactNonflowGuardsDec28 at g
 unfold ActualFlex40CompleteIntervalReadyDec28 at h0 h1 ⊢
 dsimp only at g h0 h1 ⊢
 obtain ⟨ha,hb,seats,mlo,mhi,pay⟩:=g
 obtain ⟨_,_,_,_,_,r0,_⟩:=h0
 obtain ⟨_,_,_,_,_,r1,_⟩:=h1
 have ap:0<a:=by omega
 have flow0:RealFlow (actualFlexSupplyDec28 a b0 t) (actualFlexReceiverWeightDec28 a b0 t)
      (actualFlexReceiverCellDec28 a b0 t) (actualFlexReceiverCostDec28 a b0 t):=
   (actual_variable_incoming_budget_iff_one_pass_bool ap _ _ _ _).mpr r0
 have flow1:RealFlow (actualFlexSupplyDec28 a b1 t) (actualFlexReceiverWeightDec28 a b1 t)
      (actualFlexReceiverCellDec28 a b1 t) (actualFlexReceiverCostDec28 a b1 t):=
   (actual_variable_incoming_budget_iff_one_pass_bool ap _ _ _ _).mpr r1
 have flow:=actual_variable_incoming_flow_integral_interpolation ap
   (actualFlexSupplyDec28 a b0 t) (actualFlexReceiverWeightDec28 a b0 t)
   (actualFlexReceiverCellDec28 a b0 t) (actualFlexReceiverCostDec28 a b0 t)
   (actualFlexSupplyDec28 a b1 t) (actualFlexReceiverWeightDec28 a b1 t)
   (actualFlexReceiverCellDec28 a b1 t) (actualFlexReceiverCostDec28 a b1 t)
   (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t)
   (actualFlexReceiverCellDec28 a b t) (actualFlexReceiverCostDec28 a b t)
   w0 w1 hw0 hw1 hp hu hw hc hk flow0 flow1
 have check:= (actual_variable_incoming_budget_iff_one_pass_bool ap _ _ _ _).mp flow
 exact ⟨ha,hb,seats,mlo,mhi,check,pay⟩

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex40_ready_from_two_actual_affine_endpoint_flows
EXACT_SOURCE_6_LEAN
printf '%s  %s\n' '14b296d6b36746f086625616afbb4a054dab02f237b4fe9148efbd3e960ceefb' 'ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean <<'EXACT_SOURCE_6_AUD'
import ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd
noncomputable section

example (a b t:Nat):
 ActualFlex40ExactNonflowGuardsDec28 a b t=
 (let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
  let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
  4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧
  b≤2*m∧m+1≤b∧
  ∀g,(0<d g∧3*d g+2≤M g)∧1≤c-b-d ((finRotate a).symm g)):=rfl

example (a b0 b b1 t:Nat)(w0 w1:Int)(hw0:0≤w0)(hw1:0≤w1)(hp:0<w0+w1)
 (hu:∀i,(actualFlexSupplyDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexSupplyDec28 a b0 t i:Int)+w1*(actualFlexSupplyDec28 a b1 t i:Int))
 (hw:∀i,(actualFlexReceiverWeightDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverWeightDec28 a b0 t i:Int)+w1*(actualFlexReceiverWeightDec28 a b1 t i:Int))
 (hc:∀i,(actualFlexReceiverCellDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverCellDec28 a b0 t i:Int)+w1*(actualFlexReceiverCellDec28 a b1 t i:Int))
 (hk:∀i,(actualFlexReceiverCostDec28 a b t i:Int)*(w0+w1)=
   w0*(actualFlexReceiverCostDec28 a b0 t i:Int)+w1*(actualFlexReceiverCostDec28 a b1 t i:Int))
 (g:ActualFlex40ExactNonflowGuardsDec28 a b t)
 (h0:ActualFlex40CompleteIntervalReadyDec28 a b0 t)
 (h1:ActualFlex40CompleteIntervalReadyDec28 a b1 t):
 ActualFlex40CompleteIntervalReadyDec28 a b t :=
 actual_Flex40_ready_from_two_actual_affine_endpoint_flows a b0 b b1 t w0 w1 hw0 hw1 hp hu hw hc hk g h0 h1

end
end RectangularH3.Backwards107.YearEnd
#print axioms RectangularH3.Backwards107.YearEnd.actual_Flex40_ready_from_two_actual_affine_endpoint_flows
EXACT_SOURCE_6_AUD
printf '%s  %s\n' '7980f42006cd48aa24b8653ffa1d3495a16f71df1f686d8abfe6a2259b892d7e' 'AuditActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean'|sha256sum -c -

# Independent stages are not discarded when an unrelated source diagnostic fails.
# A dependent stage may only consume distinct actual K-accepted raw parents.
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
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
run_stage H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2 H3-FBFC-Current-Phase-H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28R2-Strict-Type-Independent-K-Dec28.tar.xz H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_eq_iff_two_integer_bounds H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_next_ceil_strictly_larger_iff H3ExactCeilAndNextRankTopAsOneSignedSlackWindowDec28.original_ceil_and_rank_top_iff_exact_signed_slack_window || true
run_stage H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28 H3-FBFC-Current-Phase-H3FlexExactFixedRemainderDegreePhaseAffineOriginalScalarsDec28-Strict-Type-Independent-K-Dec28.tar.xz H3FlexExactFixedRemainderDegreePhaseDec28.exact_owner_floor_word_is_fixed_remainder_phase H3FlexExactFixedRemainderDegreePhaseDec28.ownerBit_at_most_one H3FlexExactFixedRemainderDegreePhaseDec28.original_degree_fixed_phase H3FlexExactFixedRemainderDegreePhaseDec28.original_receiving_width_fixed_phase H3FlexExactFixedRemainderDegreePhaseDec28.original_owner_supply_affine H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_weight_affine H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cells_affine H3FlexExactFixedRemainderDegreePhaseDec28.original_receiver_cost_affine || true
run_stage H3OriginalRankTopPhaseAffineNumericWindowDec28R5 H3-FBFC-Current-Phase-H3OriginalRankTopPhaseAffineNumericWindowDec28R5-Strict-Type-Independent-K-Dec28.tar.xz H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_denominator H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_signed_slack H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_exact_original_deficit H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_nonnegative_between H3OriginalRankTopPhaseAffineNumericWindowDec28.affine_positive_between H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_rank_core_iff_actual_slack_deficit H3OriginalRankTopPhaseAffineNumericWindowDec28.true_phase_rank_core_between_endpoints H3OriginalRankTopPhaseAffineNumericWindowDec28.phase_original_strict_upper_difference_affine H3OriginalRankTopPhaseAffineNumericWindowDec28.true_FC_numeric_phase_between_endpoints || true
run_stage H3ExactIntegerAffineWindowSolverDec28R2 H3-FBFC-Current-Phase-H3ExactIntegerAffineWindowSolverDec28R2-Strict-Type-Independent-K-Dec28.tar.xz H3ExactIntegerAffineWindowSolverDec28.positive_slope_exact_integer_lower H3ExactIntegerAffineWindowSolverDec28.negative_slope_exact_integer_upper H3ExactIntegerAffineWindowSolverDec28.tighten_contains_exactly H3ExactIntegerAffineWindowSolverDec28.tighten_all_contains_exactly H3ExactIntegerAffineWindowSolverDec28.window_nonempty_iff || true
if test -f H3OriginalRankTopPhaseAffineNumericWindowDec28R5.actual-K-accepted && test -f H3ExactIntegerAffineWindowSolverDec28R2.actual-K-accepted; then run_stage H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28 H3-FBFC-Current-Phase-H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28-Strict-Type-Independent-K-Dec28.tar.xz H3OriginalRankTopPhaseAffineNumericWindowDec28.exact_current_FC_phase_window_iff_narrow_numeric_guards || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K H3ExactCurrentFCNumericPhaseWindowBelowSixteenAnd25116Dec28;fi
run_stage ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28 H3-FBFC-Current-Phase-ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.exact_extend_of_same_owner_integral_affine_values RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_flow_integral_interpolation || true
if test -f ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.actual-K-accepted;then run_stage ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28 H3-FBFC-Current-Phase-ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_Flex40_ready_from_two_actual_affine_endpoint_flows || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28;fi

printf 'NEW_PHASE_AFFINE_STAGE_ACTUAL_K_TOTAL '; find . -maxdepth 1 -name '*.actual-K-accepted' | wc -l
