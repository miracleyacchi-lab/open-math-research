#!/usr/bin/env bash
# Existing proven external TwoLite40 physical construction, exact original Core.
# Thin width-free arithmetic adapter consumes actual original R5 and packet
# theorem. No geometry reconstruction; later actual TwoLite40.grid hookup.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-two-lite-complete-canonical-check-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28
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

SEL=FBFCSelectedActualExternalTwoLite40CoreOnlyDec28




cat > "$M.lean" <<'PROOF_EOF'
import FBFCOriginalCoreToActualExternalTwoLite40CoreDec28
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3 RectangularH3.Backwards107
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Exact actual external TwoLite40 receiver geometry conditions. Its only
    existential A/B flow is replaced by the already proved complete canonical
    integer flow, with original order, seats and all receiver cells unchanged. -/
def ActualTwoLiteCanonicalCoreCheckDec28 (a b t:ℕ):Prop :=
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let P:=(finRotate a).symm
 let sig:=r*(L a b+c)-a*b*c
 let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
 let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
 let A:=FBFCNativeOriginalCoreNumericalEquivalenceDec28.A U Z
 let B:=FBFCNativeOriginalCoreNumericalEquivalenceDec28.B U Z
 b≤2*m ∧ m+1≤b ∧
 (∀i,A i+B i=U i) ∧ (∀i,A i+B (P i)=Z i) ∧
 ∀g, let e:=c-b-d (P g)
     let cells:=r-b-d (P g)
     (0<d g ∧ 3*d g+2≤M g) ∧ 1≤e ∧ cells≤(b-M g)*e ∧
     M (P (P g))+M (P (P (P g)))+(e-1)*(TwoLite40.cap38 a b t g)+RectangularH3.EarlyTransport46.balancedOwner100 a sig g≤cells

theorem actual_original_TwoLite_core_iff_complete_canonical_flow_dec28
 {a b t:ℕ}(ha:0<a):
 TwoLite40.Core a b t↔ActualTwoLiteCanonicalCoreCheckDec28 a b t := by
 constructor
 · intro h
   unfold TwoLite40.Core at h
   unfold ActualTwoLiteCanonicalCoreCheckDec28
   dsimp only at h ⊢
   obtain ⟨b2,mb,⟨A,B,flowS,flowZ⟩,rest⟩:=h
   let c:=L a b+t
   let r:=expected a b c
   let sig:=r*(L a b+c)-a*b*c
   let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
   let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
   have flow:=(FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical ha U Z).mp ⟨A,B,flowS,flowZ⟩
   exact ⟨b2,mb,flow.1,flow.2,rest⟩
 · intro h
   unfold ActualTwoLiteCanonicalCoreCheckDec28 at h
   unfold TwoLite40.Core
   dsimp only at h ⊢
   obtain ⟨b2,mb,flowS,flowZ,rest⟩:=h
   let c:=L a b+t
   let r:=expected a b c
   let sig:=r*(L a b+c)-a*b*c
   let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
   let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
   exact ⟨b2,mb,⟨FBFCNativeOriginalCoreNumericalEquivalenceDec28.A U Z,
     FBFCNativeOriginalCoreNumericalEquivalenceDec28.B U Z,flowS,flowZ⟩,rest⟩

def ActualTwoLiteCanonicalPhysicalReadyDec28 (a b t:ℕ):Prop :=
 4≤a ∧ 1≤b ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ ActualTwoLiteCanonicalCoreCheckDec28 a b t

noncomputable instance (a b t:ℕ):Decidable (ActualTwoLiteCanonicalPhysicalReadyDec28 a b t):=by
 unfold ActualTwoLiteCanonicalPhysicalReadyDec28
 unfold u5OriginalRealTwoPacketSeatsDec26 ActualTwoLiteCanonicalCoreCheckDec28
 dsimp only
 infer_instance

/-- Logical Boolean characterization (not claiming prior raw LCNF execution). -/
noncomputable def actualTwoLiteCanonicalReadyDec28 (a b t:ℕ):Bool :=
 decide (ActualTwoLiteCanonicalPhysicalReadyDec28 a b t)

theorem actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28 {a b t:ℕ}:
 actualTwoLiteCanonicalReadyDec28 a b t=true ↔
 4≤a ∧ 1≤b ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ TwoLite40.Core a b t := by
 constructor
 · intro h
   have hh:ActualTwoLiteCanonicalPhysicalReadyDec28 a b t:=of_decide_eq_true h
   exact ⟨hh.1,hh.2.1,hh.2.2.1,(actual_original_TwoLite_core_iff_complete_canonical_flow_dec28
     (by have:=hh.1;omega : 0<a)).mpr hh.2.2.2⟩
 · rintro ⟨ha,hb,seat,core⟩
   exact decide_eq_true (show ActualTwoLiteCanonicalPhysicalReadyDec28 a b t from
     ⟨ha,hb,seat,(actual_original_TwoLite_core_iff_complete_canonical_flow_dec28
       (by omega : 0<a)).mp core⟩)

/-- The previous actual original core and accepted all-owner packet proof are
    used in the already accepted adapter. Its exact domain is sufficient for
    the existing broader physical checker, with no lower width assumption. -/
theorem actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28
 {a b t:ℕ}(ha:13≤a)(seat:u5OriginalRealTwoPacketSeatsDec26 a b t)
 (tiny:U5PositiveLowPhysicalCoreDec26 a b t):
 actualTwoLiteCanonicalReadyDec28 a b t=true := by
 have core:=actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28 ha seat tiny
 have hb:1≤b:=by
   have h:=core
   unfold TwoLite40.Core at h
   dsimp only at h
   have m:=h.2.1
   omega
 exact actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28.mpr
   ⟨by omega,hb,seat,core⟩

#print axioms actual_original_TwoLite_core_iff_complete_canonical_flow_dec28
#print axioms actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28
#print axioms actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28
end
end RectangularH3.Backwards107.YearEnd
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28
namespace RectangularH3.Backwards107.YearEnd
example {a b t:ℕ}(ha:0<a):TwoLite40.Core a b t↔ActualTwoLiteCanonicalCoreCheckDec28 a b t :=
 actual_original_TwoLite_core_iff_complete_canonical_flow_dec28 ha
example {a b t:ℕ}:actualTwoLiteCanonicalReadyDec28 a b t=true ↔
 4≤a ∧ 1≤b ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ TwoLite40.Core a b t :=
 actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28
example {a b t:ℕ}(ha:13≤a)(seat:u5OriginalRealTwoPacketSeatsDec26 a b t)
 (tiny:U5PositiveLowPhysicalCoreDec26 a b t):actualTwoLiteCanonicalReadyDec28 a b t=true :=
 actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28 ha seat tiny
#print axioms actual_original_TwoLite_core_iff_complete_canonical_flow_dec28
#print axioms actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28
#print axioms actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28
end RectangularH3.Backwards107.YearEnd
AUDIT_EOF
cat > accepted-pure-fin-scalar-parents.json <<'PARENT_PIN_EOF'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "name": "FBFCExactNativeCyclicFlowMinPrefixDec28R2",
    "raw_sha": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e",
    "source_sha": "887d5a57e8c2c91f0e9e662772ad47405680019dd56e959445320f7ee2ee6f9a",
    "members": 17,
    "expected_type_count": 12,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt"
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "name": "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2",
    "raw_sha": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326",
    "source_sha": "0e5fc08617dd3e5841d85a03ed98da99dfeb22e20dbb118db4dfaee513dadb96",
    "members": 20,
    "expected_type_count": 7,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/cf85a1e5fbc17e32ff09e33c588904e26dbb741e/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt"
  },
  {
    "commit": "27f3590666c960504b56471ff7e288b1d3485c2c",
    "file": "161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt",
    "archive_sha": "4cec6653fe2f9b5ec8f2491c63db84b948507e7e09e24c1ebcec4a55a3a7f652",
    "name": "FBFCWidthCoreScalarsDec28",
    "raw_sha": "79d49c04ef0c4aa9444048a44019f7b0c97c991686c00afd46f4b4516ba15866",
    "source_sha": "948625deb56fda393c066c814774abe58bb24f11822883fc3d7c6ae1f316b892",
    "members": 17,
    "expected_type_count": 4,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/27f3590666c960504b56471ff7e288b1d3485c2c/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt"
  }
]
PARENT_PIN_EOF
cat > fetch-accepted-parents.py <<'PARENT_EOF'
import urllib.request,hashlib,tarfile,io,base64,json
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('accepted-pure-fin-scalar-parents.json')):
 req=urllib.request.Request(p['url'],headers={'User-Agent':'H3 exact independent prior proof raw'})
 with urllib.request.urlopen(req,timeout=60) as r:
  assert r.status==200;s=r.read(1500000);assert len(s)<1500000
 b=base64.b64decode(s)
 assert H(b)==p['archive_sha'],(p['name'],H(b))
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();assert len(ms)==p['members']+1 and len({x.name for x in ms})==len(ms)
  assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
  rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
  assert len(rows)==p['members'] and {n for h,n in rows}=={x.name for x in ms}-{'SHA256SUMS'}
  assert all(H(t.extractfile(n).read())==h for h,n in rows)
  n=p['name'];raw=t.extractfile(n+'.olean').read();assert H(raw)==p['raw_sha']
  assert H(t.extractfile(n+'.lean').read())==p['source_sha']
  acc=t.extractfile('acceptance.log').read().decode()
  assert f'exact_types={p["expected_type_count"]}; kernel=independent;' in acc
  Path(n+'.olean').write_bytes(raw)
  if p['name']=='FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2':
   x=t.extractfile('mathlib-raw-pins.tsv').read()
   assert H(x)=='15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5'
   Path('fin-accepted-proof-facets.tsv').write_bytes(x)
  print('EXACT_PRIOR_INDEPENDENT_RAW',n,len(raw),H(raw),f'{len(rows)}/{len(rows)}',flush=True)
PARENT_EOF




printf '%s  %s\n' 71334ee323cfada691912162039fd2a32b68169b08c022f102c4d468c1d10883 "$M.lean" 12f99d0faa90bcb68e753ffa71d2381ad8635d54f3622373231f798ba577ebca Audit.lean |sha256sum -c -|tee input-check.log
cat > exact-accepted-core-and-packet-pins.json <<'PARENT2_EOF'
{
  "core": {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "archive_bytes": 164024,
    "archive_sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": [
        30304,
        "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f"
      ],
      "FBFCNativeOriginalCoreNumericalEquivalenceDec28.olean": [
        196368,
        "fb91bd53262170c0e33799b602c89eae129bc90d5aef0dcdcdf326799c9d0cbc"
      ]
    }
  },
  "packet": {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 290144,
    "archive_sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "raw": {
      "FBFCSelectedOriginalNativePacketProofsDec28.olean": [
        411136,
        "ccaa9f39e5a81515ba6a6bc44c6bc28475c03c5c937f537ff8e376a190d377e5"
      ],
      "U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28.olean": [
        271264,
        "7eef653811262484f847ae5d26cd225f97f4f1cac0ab2e90d49f4abbf7fda2be"
      ]
    }
  }
}
PARENT2_EOF
cat > fetch-exact-accepted-core-and-packet.py <<'FETCH_EOF'
import urllib.request,hashlib,tarfile,io,base64,json,pathlib
H=lambda b:hashlib.sha256(b).hexdigest()
pins=json.load(open('exact-accepted-core-and-packet-pins.json'))
for key,p in pins.items():
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact prior actual core/packet'}),timeout=60)as r:
  assert r.status==200;s=r.read(700000);assert len(s)<700000
 b=base64.b64decode(b''.join(s.split()),validate=True);assert H(b)==p['archive_sha'] and len(b)==p['archive_bytes']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();assert len(ms)==p['members']+1 and len({x.name for x in ms})==len(ms)
  assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
  rs=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
  assert len(rs)==p['members'] and {n for h,n in rs}=={x.name for x in ms}-{'SHA256SUMS'}
  fs={n:t.extractfile(n).read() for h,n in rs}
  assert all(H(fs[n])==h for h,n in rs)
  assert fs['acceptance.log'].decode().startswith('CI_FBFC_' + ('actual_original_core_numerical_iff=accepted;' if key=='core' else 'actual_width_free_original_canonical_same_all_owner_packets=accepted;'))
  for n,(size,h) in p['raw'].items():
   raw=fs[n];assert len(raw)==size and H(raw)==h;pathlib.Path(n).write_bytes(raw)
  if key=='packet':
   raw=fs['complete-2601-proof-facets-pins.tsv'];assert H(raw)=='29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c'
   pathlib.Path('complete-2601-proof-facets-pins.tsv').write_bytes(raw)
 print('ACTUAL_PRIOR_ACCEPTED_CORE_OR_PACKET',key,p['archive_sha'],len(rs),'all original raw unchanged',flush=True)
FETCH_EOF
timeout 120 python3 fetch-accepted-parents.py |tee accepted-parents.log
timeout 120 python3 fetch-exact-accepted-core-and-packet.py|tee core-packet-parent.log


cat > actual-accepted-two-lite-core-and-adapter-pin.json <<'PIN_ADAPTER'
{
  "commit": "946ef4605b5ec5adabb21b8a511abe3f82180b29",
  "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161637555680-H3-FBFC-Actual-Native-Original-Core-And-Accepted-Canonical-Packets-Imply-Existing-True-TwoLite40-Core-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
  "archive_bytes": 213420,
  "archive_sha": "1158132989b0aa3ab63646cc5684a42d4a3f0c5a836ac07a14f9b25905e3e48a",
  "members": 24,
  "raw": {
    "FBFCSelectedActualExternalTwoLite40CoreOnlyDec28.olean": [
      19088,
      "5d46f2653be2dca1c76d7cd3161b94bba6b7741e6a38417e5b3070080bf03810"
    ],
    "FBFCOriginalCoreToActualExternalTwoLite40CoreDec28.olean": [
      362680,
      "8871db50b727818993175b3022229393c49ff2d225e458aece73574f9dd487ed"
    ]
  }
}
PIN_ADAPTER
python3 - <<'GET_ACCEPTED_ADAPTER'|tee accepted-TwoLite40-adapter-parent.log
import json,urllib.request,pathlib,hashlib,tarfile,io,base64
p=json.load(open('actual-accepted-two-lite-core-and-adapter-pin.json'));H=lambda b:hashlib.sha256(b).hexdigest()
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact prior accepted TwoLite adapter'}),timeout=60)as r:
 assert r.status==200;s=r.read(350000);assert len(s)<350000
b=base64.b64decode(b''.join(s.split()),validate=True);assert len(b)==p['archive_bytes'] and H(b)==p['archive_sha']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
 assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{'SHA256SUMS'} and all(H(t.extractfile(n).read())==h for h,n in rows)
 assert t.extractfile('acceptance.log').read().decode().startswith('CI_FBFC_actual_original_core_implies_existing_true_external_TwoLite40_Core=accepted;')
 for n,(sz,h) in p['raw'].items():
  b=t.extractfile(n).read();assert len(b)==sz and H(b)==h;pathlib.Path(n).write_bytes(b)
 print('ACTUAL_PREVIOUSLY_ACCEPTED_TWOLITE_CORE_AND_ADAPTER exact 24 members; no replay',flush=True)
GET_ACCEPTED_ADAPTER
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
export H3_PINNED_TWO_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_TWO_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_TWO_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_TWO_LITE_LEAN_PATH'].split(':')];total=0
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

/usr/bin/time -f 'canonical_TwoLite_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
test -s "$M.olean"
/usr/bin/time -f 'exact_three_types_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 audit-standard-named.py type-axioms.log RectangularH3.Backwards107.YearEnd.actual_original_TwoLite_core_iff_complete_canonical_flow_dec28 RectangularH3.Backwards107.YearEnd.actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28 RectangularH3.Backwards107.YearEnd.actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28
/usr/bin/time -f 'canonical_TwoLite_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 75 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'CI_FBFC_actual_external_TwoLite40_Core_complete_canonical_flow_and_original_geometry_conditions_iff=accepted; exact_types=3; standard3; independent_K; no_width_assumption; logical_Bool_only_not_LCNF_execution; old_original_core_covered; grid_attachment_pending; no_cut\n'|tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log actual-accepted-two-lite-core-and-adapter-pin.json exact-accepted-core-and-packet-pins.json accepted-pure-fin-scalar-parents.json core-packet-parent.log accepted-TwoLite40-adapter-parent.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Existing-External-TwoLite40-Complete-Canonical-Flow-Exact-Original-Geometry-Ready-Iff-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
