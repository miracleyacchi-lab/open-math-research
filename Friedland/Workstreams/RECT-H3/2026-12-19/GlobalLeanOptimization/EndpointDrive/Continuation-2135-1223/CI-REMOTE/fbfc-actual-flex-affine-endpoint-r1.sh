#!/usr/bin/env bash
# Original finite owner four-array integral endpoint interpolation and actual Flex40 readiness.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-actual-flex-affine-endpoint-r1'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-affine-endpoint.XXXXXXXX")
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


cat > ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean <<'SOURCE_14705_EXACT'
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
SOURCE_14705_EXACT
printf '%s  %s\n' '7306240faac6e1e1078e075faf185e69072104fac83cad1f719b4e4937c08be3' 'ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean'|sha256sum -c -
cat > AuditActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean <<'SOURCE_18375_EXACT'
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
SOURCE_18375_EXACT
printf '%s  %s\n' '8dcc830cc08caa895a3dab6621f0abdc163a575d09d900171dd2f5c04af66948' 'AuditActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28.lean'|sha256sum -c -
cat > ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean <<'SOURCE_20004_EXACT'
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
SOURCE_20004_EXACT
printf '%s  %s\n' '14b296d6b36746f086625616afbb4a054dab02f237b4fe9148efbd3e960ceefb' 'ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean'|sha256sum -c -
cat > AuditActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean <<'SOURCE_23934_EXACT'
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
SOURCE_23934_EXACT
printf '%s  %s\n' '7980f42006cd48aa24b8653ffa1d3495a16f71df1f686d8abfe6a2259b892d7e' 'AuditActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28.lean'|sha256sum -c -

run_new_exact () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1|tee "$T.strict.log"
 python3 audit-standard-named.py "$T.strict.log" "$@"
 /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1|tee "$T.type-axioms.log"
 python3 audit-standard-named.py "$T.type-axioms.log" "$@"
 /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" 2>&1|tee "$T.kernel.log"
 grep -Fx "replaying $T" "$T.kernel.log"
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then exit 5;fi
 printf 'FBFC_ACTUAL_AFFINE_ENDPOINT_EXACT_NAMED_TYPES_STANDARD3_INDEPENDENT_K=accepted; module=%s; no_cut; actual physical Grid root use separately required\n' "$T"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.strict.json" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"
}
run_new_exact ActualFiniteOwnerVariableIncomingFlowIntegralInterpolationDec28 H3-FBFC-True-Original-Fin-Variable-Incoming-Exact-Four-Arrays-Affine-Endpoint-Integral-Flow-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.exact_extend_of_same_owner_integral_affine_values RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28.actual_variable_incoming_flow_integral_interpolation
run_new_exact ActualOriginalFlex40ReadyFromSameOwnerAffineEndpointFlowAndExactGuardsDec28 H3-FBFC-Actual-Original-Flex40-Ready-All-Intermediate-Same-Owner-Affine-Endpoint-Flows-And-Exact-Guards-Strict-Type-Independent-K-Dec28.tar.xz RectangularH3.Backwards107.YearEnd.actual_Flex40_ready_from_two_actual_affine_endpoint_flows
