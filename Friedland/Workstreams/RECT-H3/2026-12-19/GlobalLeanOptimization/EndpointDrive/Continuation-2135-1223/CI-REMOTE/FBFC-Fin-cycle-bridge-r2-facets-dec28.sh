#!/usr/bin/env bash
# Exact original Fin owner cyclic flow, using actual finite root rotation and previously verified pure Init raw.
# This capsule performs no GitHub writes and proves no GridSpan or official-root cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-fin-cycle-bridge-r2-facets-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-fin-flow.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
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
# Fixed Git companion containing all 564 raw/private/server triples.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/FBFC-Fin-Rotate-1692-proof-facets-pins-dec28-R2.tsv.gz.b64.txt" -o mathlib-raw-pins.tsv.gz.b64
base64 -d mathlib-raw-pins.tsv.gz.b64 > mathlib-raw-pins.tsv.gz
printf '%s  %s\n' 43d65271c66eea5f2e09417fcab4870f28ba96b6836338a53baa2f8f886c13ee mathlib-raw-pins.tsv.gz | sha256sum -c -
gzip -dc mathlib-raw-pins.tsv.gz > mathlib-raw-pins.tsv
printf '%s  %s\n' 15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5 mathlib-raw-pins.tsv | sha256sum -c -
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
cat > "$M.lean" <<'H3_SOURCE_EOF'
import Mathlib.Logic.Equiv.Fin.Rotate
import FBFCExactNativeCyclicFlowMinPrefixDec28R2

/- The same exact native owner labels as in U5PositiveLowPhysicalCoreDec26.
   No enumeration or new physical geometry. -/
namespace RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
abbrev C := RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev

def extendOwner (U : Fin n→Nat) (j : Nat) : Nat :=
  if h:j<n then U ⟨j,h⟩ else 0

theorem extend_at_actual_owner (U:Fin n→Nat) (i:Fin n) :
    extendOwner U i.val=U i := by
  simp [extendOwner,i.isLt]

theorem original_reverse_rotate_is_exact_canonical_predecessor (i:Fin n) :
    ((finRotate n).symm i).val=C n i.val := by
  rcases n with _|n
  · exact Fin.elim0 i
  · by_cases h:i.val=0
    · have hi:i=0:=Fin.ext h
      have eq:(finRotate (n+1)).symm i=Fin.last n:=by
        apply (finRotate (n+1)).injective
        rw [Equiv.apply_symm_apply,finRotate_last,hi]
      rw [eq]
      simp [C,RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev,h]
    · have hne:i≠0:=by
        intro eq
        apply h
        simpa [eq]
      rw [coe_finRotate_symm_of_ne_zero hne]
      simp [C,RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev,h]

def actualCanonicalOwnerB (U Z:Fin n→Nat) (i:Fin n):Nat :=
  RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalB (extendOwner U) (extendOwner Z) n i.val

def actualCanonicalOwnerA (U Z:Fin n→Nat) (i:Fin n):Nat :=
  RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalA (extendOwner U) (extendOwner Z) n i.val

theorem actual_original_Fin_owner_flow_iff_canonical
    (hn:0<n) (U Z:Fin n→Nat) :
    (∃A B:Fin n→Nat, (∀ i,A i+B i=U i) ∧
      (∀i,A i+B ((finRotate n).symm i)=Z i)) ↔
    ((∀i,actualCanonicalOwnerA U Z i+actualCanonicalOwnerB U Z i=U i) ∧
      (∀i,actualCanonicalOwnerA U Z i+actualCanonicalOwnerB U Z ((finRotate n).symm i)=Z i)) := by
  constructor
  · rintro ⟨A,B,su,rz⟩
    have gs (i:Nat) (hi:i<n) :
        extendOwner A i+extendOwner B i=extendOwner U i:=by
      simpa [extendOwner,hi] using su ⟨i,hi⟩
    have gz (i:Nat) (hi:i<n) :
        extendOwner A i+extendOwner B (C n i)=extendOwner Z i:=by
      let j:Fin n:=⟨i,hi⟩
      have eq:((finRotate n).symm j).val=C n i:=
        original_reverse_rotate_is_exact_canonical_predecessor j
      change extendOwner A j.val+extendOwner B (C n i)=extendOwner Z j.val
      rw [←eq]
      simpa only [extend_at_actual_owner] using rz j
    have g:=RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.actual_canonical_two_way_cycle_flow_from_any_original_solution
      n hn (extendOwner U) (extendOwner Z) (extendOwner A) (extendOwner B) gs gz
    refine ⟨?_,?_⟩
    · intro i
      have e:=g.1 i.val i.isLt
      simpa [actualCanonicalOwnerA,actualCanonicalOwnerB,extend_at_actual_owner] using e
    · intro i
      have e:=g.2.1 i.val i.isLt
      change RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalA (extendOwner U) (extendOwner Z) n i.val+
        RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalB (extendOwner U) (extendOwner Z) n (C n i.val)=extendOwner Z i.val at e
      rw [←original_reverse_rotate_is_exact_canonical_predecessor i] at e
      simpa [actualCanonicalOwnerA,actualCanonicalOwnerB,extend_at_actual_owner] using e
  · intro h
    exact ⟨actualCanonicalOwnerA U Z,actualCanonicalOwnerB U Z,h⟩
end RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
H3_SOURCE_EOF
cat > Audit.lean <<'H3_AUDIT_EOF'
import FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
namespace H3ActualFinCycleAuditDec28R2
open RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
example : Nat→Nat→Nat := C
example {n:Nat} : (Fin n→Nat)→Nat→Nat := extendOwner
example {n:Nat} : ∀(U:Fin n→Nat)(i:Fin n),extendOwner U i.val=U i := extend_at_actual_owner
example {n:Nat} : ∀ i:Fin n, ((finRotate n).symm i).val=RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev n i.val :=
 original_reverse_rotate_is_exact_canonical_predecessor
example {n:Nat} : (Fin n→Nat)→(Fin n→Nat)→Fin n→Nat := actualCanonicalOwnerB
example {n:Nat} : (Fin n→Nat)→(Fin n→Nat)→Fin n→Nat := actualCanonicalOwnerA
example {n:Nat} : 0<n→∀ (U Z:Fin n→Nat),
 (∃A B:Fin n→Nat,(∀ i,A i+B i=U i)∧(∀i,A i+B ((finRotate n).symm i)=Z i)) ↔
 ((∀i,actualCanonicalOwnerA U Z i+actualCanonicalOwnerB U Z i=U i)∧
  (∀i,actualCanonicalOwnerA U Z i+actualCanonicalOwnerB U Z ((finRotate n).symm i)=Z i)) :=
 actual_original_Fin_owner_flow_iff_canonical
end H3ActualFinCycleAuditDec28R2
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.C
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.C
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extendOwner
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extendOwner
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extend_at_actual_owner
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extend_at_actual_owner
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.original_reverse_rotate_is_exact_canonical_predecessor
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.original_reverse_rotate_is_exact_canonical_predecessor
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerB
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerB
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerA
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerA
#check @RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical
#print axioms RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical
H3_AUDIT_EOF
cat > audit-decls.txt <<'H3_DECLS_EOF'
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.C
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extendOwner
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.extend_at_actual_owner
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.original_reverse_rotate_is_exact_canonical_predecessor
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerB
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerA
RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical
H3_DECLS_EOF
printf '%s  %s\n' 7be5daa1119257a3c655c4a9e99bbbc54c4ff1059b46c00dbbaea4a734adcfb6 "$M.lean" bc7e5b715dcfe98b5d310039f3bf4dbd31fec509d16764340b6aca769239324b Audit.lean a04324e57ddd071d2921a1b4af8bafee7ffb37218db6cb11cd4fc7487beaae2f audit-decls.txt | sha256sum -c - | tee input-check.log
# Strict frontend, independently replayed kernel, and exact type / axiom audit.
# No native_decide, unchecked supply, sorry, additional axioms, or kernel TC skip.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$M.lean"; then exit 4; fi
/usr/bin/time -f 'strict_elapsed_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 47 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1 | tee strict.log
test -s "$M.olean"
/usr/bin/time -f 'type_axiom_elapsed_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 47 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1 | tee type-axioms.log
python3 - <<'PY' | tee axioms-verified.log
import re
from pathlib import Path
names=Path('audit-decls.txt').read_text().splitlines()
out=Path('type-axioms.log').read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(n for n,_ in rows)==sorted(names),rows
assert all(not (set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
assert 'sorryAx' not in out and 'error:' not in out
print(f'exact_types_accepted={len(names)}; named_axiom_audits_accepted={len(rows)}; standard3_only=true')
PY
/usr/bin/time -f 'independent_elapsed_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 47 leanchecker -v "$M" 2>&1 | tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log; then exit 5; fi
cat strict.metrics type.metrics kernel.metrics
printf 'CI_FBFC_native_fin_cycle_bridge=accepted; exact_types=7; kernel=independent; gridspan=not_claimed; root_cut=not_claimed; publication=none\n' | tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean audit-decls.txt strict.log type-axioms.log kernel.log strict.metrics type.metrics kernel.metrics axioms-verified.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log parent-raw-check.log mathlib-pin-check.log mathlib-raw-pins.tsv)
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
B=$(stat -c %s "$A")
DIG=$(sha256sum "$A" | cut -d' ' -f1)
if (( B > 1048576 )); then printf 'H3_ARTIFACT_TOO_LARGE %s %s %s\n' "$A" "$B" "$DIG"; exit 6; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$A" "$B" "$DIG"
base64 -w3000 "$A" | sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$DIG"
