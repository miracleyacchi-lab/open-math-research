#!/usr/bin/env bash
# Exact original native canonical-flow iff using the ALREADY accepted exact
# selected original arithmetic raw; no generator/declaration replay and no donor transfers.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-exact-core-iff-accepted-raw-r5-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCNativeOriginalCoreNumericalEquivalenceDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_and_Floor_Div lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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

SEL=FBFCActualOriginalCoreDefinitionsSelectedDec28
cat > "$M.lean" <<'PROOF_EOF'
import FBFCActualOriginalCoreDefinitionsSelectedDec28
import FBFCWidthCoreScalarsDec28
import FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28

/-- The verified canonical two-way native flow. The original recognized
    Fin owner labels and their exact rotation are retained. -/
def B {a:ℕ} (U Z:Fin a→ℕ) (i:Fin a):ℕ :=
  RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerB U Z i
def A {a:ℕ} (U Z:Fin a→ℕ) (i:Fin a):ℕ :=
  RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerA U Z i

/-- Every required numerical physical receiver inequality remains the actual
original unwindowed core condition. Only the existential two-way flow is paid
by our explicit A/B values and their complete exact check. -/
def CoreCheck (a b t:ℕ):Prop :=
  let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let D:=2*m-b
  let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
  let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
  let N:=finRotate a
  let sig:=r*(L a b+c)-a*b*c
  let sg:=RectangularH3.EarlyTransport46.balancedOwner100 a sig
  let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
  let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
  0<D ∧ D<14 ∧
  (∀i,A U Z i+B U Z i=U i) ∧
  (∀i,A U Z i+B U Z (N.symm i)=Z i) ∧
  ∀ i g:Fin a,
    let ell:=c-b-d (N.symm g)
    (3≤(M i-3)/(d i+1) ∧ M i≤((M i-3)/(d i+1))*ell) ∧
    (a≤ell ∧ ell≤a+30) ∧
    r-b-d (N.symm g)≤(b-M g)*ell ∧
    4*(m+1)+15*(a+30)+sg g≤r-b-d (N.symm g)

theorem actual_original_positive_core_from_the_verified_direct_integer_flow
    {a b t:ℕ}(h:CoreCheck a b t):RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t := by
  unfold CoreCheck at h
  unfold RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
  dsimp only at h ⊢
  obtain ⟨pos,small,flowS,flowZ,rest⟩:=h
  let c:=L a b+t
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
  let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
  exact ⟨pos,small,⟨A U Z,B U Z,flowS,flowZ⟩,rest⟩

theorem actual_original_core_iff_verified_canonical_check
    {a b t:ℕ}(ha:13≤a):
    RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t↔CoreCheck a b t := by
  constructor
  · intro h
    unfold RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 at h
    unfold CoreCheck
    dsimp only at h ⊢
    obtain ⟨pos,small,⟨W,V,flowS,flowZ⟩,rest⟩:=h
    let c:=L a b+t
    let r:=expected a b c
    let sig:=r*(L a b+c)-a*b*c
    let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
    let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
    have flow:=(RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical
      (n:=a) (by omega : 0<a) U Z).mp ⟨W,V,flowS,flowZ⟩
    exact ⟨pos,small,flow.1,flow.2,rest⟩
  · exact actual_original_positive_core_from_the_verified_direct_integer_flow

def ValidCheck (a b t:ℕ):Prop :=
  13≤a ∧ RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t ∧ CoreCheck a b t

noncomputable instance (a b t:ℕ):Decidable (ValidCheck a b t):=by
  unfold ValidCheck RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 CoreCheck
  dsimp only
  infer_instance

/-- Logical decision characterization; selected original proof raws do not carry executable LCNF code. -/
noncomputable def ready (a b t:ℕ):Bool:=decide (ValidCheck a b t)

theorem exact_actual_ready_boolean_iff_original_seats_and_core {a b t:ℕ} :
    ready a b t=true↔
    13≤a ∧ RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t ∧ RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t := by
  constructor
  · intro h
    have h':ValidCheck a b t:=of_decide_eq_true h
    exact ⟨h'.1,h'.2.1,(actual_original_core_iff_verified_canonical_check h'.1).mpr h'.2.2⟩
  · rintro ⟨ha,seat,core⟩
    exact decide_eq_true (show ValidCheck a b t from
      ⟨ha,seat,(actual_original_core_iff_verified_canonical_check ha).mp core⟩)


theorem original_physical_core_supplies_all_actual_scalar_room_without_width
    {a b t:ℕ}(tiny:RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t):
    let c:=L a b+t
    let r:=expected a b c
    let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
    let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) := by
  unfold RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 at tiny
  dsimp only at tiny ⊢
  obtain ⟨_,_,_,pay⟩:=tiny
  let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
  let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
  let N:=finRotate a
  let sig:=r*(L a b+c)-a*b*c
  let sg:=RectangularH3.EarlyTransport46.balancedOwner100 a sig
  let dp:=fun i=>d (N.symm i)
  let ell:=fun i=>c-b-dp i
  exact RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
    (a:=a) (b:=b) (r:=r) (m:=m) M d dp ell sg
    (fun i=>(pay i i).1.1) (fun i=>(pay i i).2.2.1) (fun i=>(pay i i).2.2.2)

#check @actual_original_core_iff_verified_canonical_check
#check @exact_actual_ready_boolean_iff_original_seats_and_core
#check @original_physical_core_supplies_all_actual_scalar_room_without_width
#print axioms actual_original_positive_core_from_the_verified_direct_integer_flow
#print axioms actual_original_core_iff_verified_canonical_check
#print axioms exact_actual_ready_boolean_iff_original_seats_and_core
#print axioms original_physical_core_supplies_all_actual_scalar_room_without_width
end RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import FBFCNativeOriginalCoreNumericalEquivalenceDec28
open RectangularH3 RectangularH3.Backwards107
open RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28
namespace H3NativeOriginalCoreActualTypeAuditDec28
example {a b t:ℕ} : CoreCheck a b t→RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t :=
 actual_original_positive_core_from_the_verified_direct_integer_flow
example {a b t:ℕ} (ha:13≤a) : RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t↔CoreCheck a b t :=
 actual_original_core_iff_verified_canonical_check ha
example {a b t:ℕ} : ready a b t=true↔
  13≤a ∧ RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t ∧ RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t :=
 exact_actual_ready_boolean_iff_original_seats_and_core
example {a b t:ℕ} (tiny:RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t):
    let c:=L a b+t
    let r:=expected a b c
    let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
    let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
 original_physical_core_supplies_all_actual_scalar_room_without_width tiny
end H3NativeOriginalCoreActualTypeAuditDec28
#check @RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#print axioms RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#check @RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#print axioms RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#check @RectangularH3.L
#print axioms RectangularH3.L
#check @RectangularH3.expected
#print axioms RectangularH3.expected
#check @RectangularH3.EarlyTransport46.balancedOwner100
#print axioms RectangularH3.EarlyTransport46.balancedOwner100
#check @RectangularH3.EarlyTransport46.thirdDegree100
#print axioms RectangularH3.EarlyTransport46.thirdDegree100
#check @RectangularH3.PaperPencil.nativeSupplyU6
#print axioms RectangularH3.PaperPencil.nativeSupplyU6
#check @RectangularH3.PaperPencil.nativeZtoTwoU6
#print axioms RectangularH3.PaperPencil.nativeZtoTwoU6
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
AUDIT_EOF
cat > audit-decls.txt <<'DECLS_EOF'
RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
RectangularH3.L
RectangularH3.expected
RectangularH3.EarlyTransport46.balancedOwner100
RectangularH3.EarlyTransport46.thirdDegree100
RectangularH3.PaperPencil.nativeSupplyU6
RectangularH3.PaperPencil.nativeZtoTwoU6
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
DECLS_EOF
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
printf '%s  %s\n' 8fbc9df7985e2e6b9513815588ad535d036f894c6c970e59bf609bd6848ca48b "$M.lean" df27919bd586191e27694dd155f4c5d8949d7cbd2a419bd04f4b835228f6654e Audit.lean |sha256sum -c - | tee input-check.log
timeout 120 python3 fetch-accepted-parents.py | tee accepted-parents.log
cat > accepted-selected-original-pin.json <<'SEL_PIN'
{
  "commit": "94b7f1945207af7ff7c1188ea7153bd7728a4610",
  "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161605540500-H3-FBFC-Exact-Selected-Original-Core-Arithmetic-Definitions-DoCheck-And-Independent-K-Dec28.tar.xz.b64.txt",
  "archive_bytes": 121360,
  "archive_sha": "e11599799feba8b998363928b25e60544cd197dcb3c17487c9761db1fb70bbfe",
  "raw_module": "FBFCActualOriginalCoreDefinitionsSelectedDec28",
  "raw_bytes": 30304,
  "raw_sha": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f",
  "member_count": 30,
  "prior_actual_job": 161605540500
}
SEL_PIN
cat > fetch-accepted-selected-original.py <<'SEL_FETCH'
import urllib.request,pathlib,tarfile,base64,io,hashlib,json
p=json.load(open('accepted-selected-original-pin.json'));H=lambda b:hashlib.sha256(b).hexdigest()
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact already-checked original arithmetic selected raw'}),timeout=60)as r:
 assert r.status==200;s=r.read(300000);assert len(s)<300000
b=base64.b64decode(b''.join(s.split()),validate=True);assert len(b)==p['archive_bytes'] and H(b)==p['archive_sha']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 ms=t.getmembers();assert len(ms)==p['member_count']+1 and len({x.name for x in ms})==len(ms)
 assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
 rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
 assert len(rows)==p['member_count'] and {n for h,n in rows}=={x.name for x in ms}-{'SHA256SUMS'}
 assert all(H(t.extractfile(n).read())==h for h,n in rows)
 n=p['raw_module']+'.olean';raw=t.extractfile(n).read();assert H(raw)==p['raw_sha'] and len(raw)==p['raw_bytes']
 assert t.extractfile('selected-acceptance.log').read().decode().startswith('CI_FBFC_selected_original_definitions=accepted; original_root_exact_types=8; explicit_doCheck_true; independent_K; std3;')
 assert H(t.extractfile('complete-2394-proof-facets-pins.tsv').read())=='3fea19dce7a7239209c397669c2293bdcbd834950d6b6f15fbd1ff62db1819c0'
 pathlib.Path(n).write_bytes(raw)
 print('EXACT_PREVIOUSLY_ACCEPTED_SELECTED_ORIGINAL_RAW',n,len(raw),H(raw),f'{len(rows)}/{len(rows)}','no replay',flush=True)
SEL_FETCH
timeout 90 python3 fetch-accepted-selected-original.py |tee selected-original-parent.log
# fixed Mathlib cache, only the two direct standard imports plus authentic proof facets
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export H3_PINNED_CORE_LEAN_PATH="$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$W:$H3_PINNED_CORE_LEAN_PATH"
export LEAN_KERNEL_PATH="$LEAN_PATH"
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/FBFC-Core-Floor-Div-702-new-proof-facets-pins-dec28.tsv.gz.b64.txt" -o new-proof-facets.tsv.gz.b64
base64 -d new-proof-facets.tsv.gz.b64 > new-proof-facets.tsv.gz
printf '%s  %s\n' 8903f2f64f1126d09fa1fbace98ad6a4c344e8fc6be2e8d3b71468cd3fb1e3ff new-proof-facets.tsv.gz | sha256sum -c -
gzip -dc new-proof-facets.tsv.gz > new-proof-facets.tsv
printf '%s  %s\n' 4a4a43844b937692f2332b7f458f0abf5259faa1e76af56413a99da7e21ec012 new-proof-facets.tsv 15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5 fin-accepted-proof-facets.tsv |sha256sum -c -
python3 - <<'PY' | tee mathlib-raw-facet-check.log
from pathlib import Path
import hashlib,os
a=Path('fin-accepted-proof-facets.tsv').read_text().splitlines();b=Path('new-proof-facets.tsv').read_text().splitlines()
assert len(a)==1692 and len(b)==702 and not set(a)&set(b)
def order(line):
 name=line.split('\t')[2];m,s=name.split('.olean',1);return (m.replace('/','.'),{'':0,'.private':1,'.server':2}[s])
rows=sorted(a+b,key=order);data=('\n'.join(rows)+'\n').encode()
assert hashlib.sha256(data).hexdigest()=='3fea19dce7a7239209c397669c2293bdcbd834950d6b6f15fbd1ff62db1819c0'
Path('complete-2394-proof-facets-pins.tsv').write_bytes(data)
paths=[Path(x) for x in os.environ['H3_PINNED_CORE_LEAN_PATH'].split(':')];total=0
for row in rows:
 sha,size,name=row.split('\t'); p=next((x/name for x in paths if (x/name).is_file()),None)
 assert p is not None,(name,'MISSING PINNED MATHLIB FACET')
 bb=p.read_bytes(); assert len(bb)==int(size) and hashlib.sha256(bb).hexdigest()==sha,name
 total+=len(bb)
assert total==529428728 and len(rows)==2394
print('fixed_standard_proof_facets_2394_of_2394; 798 raw/private/server triples; exact_bytes='+str(total))
PY
# Actual native original core/seat predicates and same native owner finite flow.
 /usr/bin/time -f 'core_iff_strict_elapsed_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1 |tee strict.log
test -s "$M.olean"
 /usr/bin/time -f 'exact_original_type_axioms_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1 |tee type-axioms.log
python3 - <<'PY' |tee axioms-verified.log
import re
from pathlib import Path
names=Path('audit-decls.txt').read_text().splitlines();out=Path('type-axioms.log').read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(n for n,_ in rows)==sorted(names),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows),rows
assert 'sorryAx' not in out and 'error:' not in out
print('exact_selected_original_def_type_audits=8; exact_native_core_proof_types=4; standard3_only=true')
PY
/usr/bin/time -f 'native_core_independent_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 75 leanchecker -v "$M" 2>&1 |tee kernel.log
grep -Fx "replaying $M" kernel.log

if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log; then exit 5; fi
printf 'CI_FBFC_actual_original_core_numerical_iff=accepted; already_accepted_original_selected_definitions=doCheck_true_and_independent_K_no_replay; actual_native_core_types=4; std3; logical_decision_characterization_only_no_LCNF_execution_claim; real_gridspan=not_claimed; official_cut=not_claimed\n'|tee acceptance.log
files=("$M.lean" "$M.olean" "$SEL.olean" Audit.lean audit-decls.txt strict.log type-axioms.log kernel.log strict.metrics type.metrics kernel.metrics axioms-verified.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log accepted-pure-fin-scalar-parents.json fetch-accepted-parents.py accepted-parents.log accepted-selected-original-pin.json fetch-accepted-selected-original.py selected-original-parent.log complete-2394-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
emit_verified_return "$A" "$A"
