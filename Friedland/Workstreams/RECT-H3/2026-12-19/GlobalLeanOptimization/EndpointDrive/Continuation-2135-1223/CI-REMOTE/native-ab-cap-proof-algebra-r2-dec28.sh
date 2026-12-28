#!/usr/bin/env bash
# Pure exact native cap algebra; hypotheses remain explicit until genuine kernel attachment.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'native-ab-cap-proof-algebra-r2-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=H3ExactNativeCapProofAlgebraDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=no_official_runtime_only lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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

cat > "$M.lean" <<'PROOF_EOF'
import Lean
namespace H3ExactNativeCapProofAlgebraDec28

abbrev Pred := Nat→Nat→Nat→Prop
def Box (need B:Pred):Prop := ∀a b r, B a b r→need a b r
def Cap (B:Pred)(R:Nat):Pred := fun a b r=>B a b r ∧ r≤R
def WholeA:Pred := fun a b r=>13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343
def WholeB:Pred := fun a b r=>25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤8227
-- The parentheses match the original native boxes exactly.
def BaseA:Pred := fun a b r=>
 (13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343 ∧ (a,b,r)≠(13,13,94)) ∧ (a,b,r)≠(22,23,267)
def Early (six chart B:Pred):Pred := fun a b r=>(B a b r ∧ six a b r) ∧ chart a b r
def Quota (quota B:Pred):Pred := fun a b r=>
 B a b r ∧ quota a b r ∧ (a≤24→b≤64→r≤1277) ∧ (a≤47→b≤187→r≤8092)
def Dual (dual B:Pred):Pred := fun a b r=>B a b r ∧ dual a b r
def Reg (six chart quota dual B:Pred):Pred :=
 Dual dual (Quota quota (Early six chart B))
def Parity (parity B:Pred):Pred := fun a b r=>B a b r ∧ parity a b r
def CurrentA (six chart quota dual:Pred):Pred := fun a b r=>
 ((Reg six chart quota dual BaseA a b r ∧ r≤1045) ∧ (a,b,r)≠(15,15,122)) ∧
 (a,b,r)≠(19,21,212) ∧ (a,b,r)≠(14,19,143)
def CurrentB (six chart quota dual parity:Pred):Pred := fun a b r=>
 (Reg six chart quota dual WholeB a b r ∧ r≤7195) ∧ parity a b r

theorem exact_reg_cap_commute (six chart quota dual B:Pred)(R a b r:Nat):
 Reg six chart quota dual (Cap B R) a b r ↔ Cap (Reg six chart quota dual B) R a b r := by
 unfold Reg Dual Quota Early Cap
 constructor
 · rintro ⟨⟨⟨⟨h,h6⟩,hc⟩,hq,hA,hB⟩,hd⟩
   exact ⟨⟨⟨⟨⟨h.1,h6⟩,hc⟩,hq,hA,hB⟩,hd⟩,h.2⟩
 · rintro ⟨⟨⟨⟨⟨h,h6⟩,hc⟩,hq,hA,hB⟩,hd⟩,rmax⟩
   exact ⟨⟨⟨⟨⟨h,rmax⟩,h6⟩,hc⟩,hq,hA,hB⟩,hd⟩

theorem exact_native_reg_cap_box_iff
 (N six chart quota dual B:Pred)(R:Nat)
 (lower:∀a b r,B a b r→13≤a)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S)):
 Box N (Cap B R) ↔ Box N (Cap (Reg six chart quota dual B) R) := by
 have e:Box N (Cap B R)↔Box N (Reg six chart quota dual (Cap B R)) :=
   (earlyEq (Cap B R)).trans ((quotaEq (Early six chart (Cap B R))
     (fun a b r p=>lower a b r p.1.1.1)).trans (dualEq (Quota quota (Early six chart (Cap B R)))))
 apply e.trans
 constructor
 · intro h a b r p
   exact h a b r ((exact_reg_cap_commute six chart quota dual B R a b r).mpr p)
 · intro h a b r p
   exact h a b r ((exact_reg_cap_commute six chart quota dual B R a b r).mp p)

-- Both old physical point suppliers and original true generic box equivalences
-- must be supplied by already accepted actual native proofs at integration.
theorem exact_native_A949_cap (O N six chart quota dual:Pred)
 (compatible:∀S,Box O S↔Box N S)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S))
 (oldA:Box O (Cap WholeA 949)→Box O WholeA)
 (p94:N 13 13 94)(p267:N 22 23 267)(p122:N 15 15 122)(p212:N 19 21 212)(p143:N 14 19 143) :
 Box N (CurrentA six chart quota dual) ↔ Box N (Cap (CurrentA six chart quota dual) 949) := by
 constructor
 · intro h a b r p
   exact h a b r p.1
 · intro h
   have regular:Box N (Cap (Reg six chart quota dual BaseA) 949) := by
     intro a b r p
     by_cases h122:(a,b,r)=(15,15,122)
     · simp only [Prod.mk.injEq] at h122
       obtain ⟨rfl,rfl,rfl⟩:=h122
       exact p122
     by_cases h212:(a,b,r)=(19,21,212)
     · simp only [Prod.mk.injEq] at h212
       obtain ⟨rfl,rfl,rfl⟩:=h212
       exact p212
     by_cases h143:(a,b,r)=(14,19,143)
     · simp only [Prod.mk.injEq] at h143
       obtain ⟨rfl,rfl,rfl⟩:=h143
       exact p143
     exact h a b r ⟨⟨⟨⟨p.1,Nat.le_trans p.2 (by decide : 949≤1045)⟩,h122⟩,h212,h143⟩,p.2⟩
   have native:Box N (Cap BaseA 949) :=
     (exact_native_reg_cap_box_iff N six chart quota dual BaseA 949
       (fun _ _ _ p=>p.1.1) earlyEq quotaEq dualEq).mpr regular
   have full:Box N (Cap WholeA 949) := by
     intro a b r p
     by_cases h94:(a,b,r)=(13,13,94)
     · simp only [Prod.mk.injEq] at h94
       obtain ⟨rfl,rfl,rfl⟩:=h94
       exact p94
     by_cases h267:(a,b,r)=(22,23,267)
     · simp only [Prod.mk.injEq] at h267
       obtain ⟨rfl,rfl,rfl⟩:=h267
       exact p267
     obtain ⟨⟨ha,hb,hw,hr⟩,cut⟩:=p
     exact native a b r ⟨⟨⟨ha,hb,hw,hr,h94⟩,h267⟩,cut⟩
   have old:Box O WholeA := oldA ((compatible (Cap WholeA 949)).mpr full)
   have nativeAll:Box N WholeA := (compatible WholeA).mp old
   intro a b r p
   have base:BaseA a b r:=p.1.1.1.1.1.1.1
   obtain ⟨⟨ha,hb,hw,hr,_⟩,_⟩:=base
   exact nativeAll a b r ⟨ha,hb,hw,hr⟩

theorem exact_native_B5618_cap (O N six chart quota dual parity:Pred)
 (compatible:∀S,Box O S↔Box N S)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S))
 (parityEq:∀S,Box N S↔Box N (Parity parity S))
 (oldB:Box O (Cap WholeB 5618)→Box O WholeB) :
 Box N (CurrentB six chart quota dual parity) ↔ Box N (Cap (CurrentB six chart quota dual parity) 5618) := by
 constructor
 · intro h a b r p
   exact h a b r p.1
 · intro h
   have regular:Box N (Cap (Reg six chart quota dual WholeB) 5618) := by
     apply (parityEq (Cap (Reg six chart quota dual WholeB) 5618)).mpr
     intro a b r p
     exact h a b r ⟨⟨⟨p.1.1,Nat.le_trans p.1.2 (by decide : 5618≤7195)⟩,p.2⟩,p.1.2⟩
   have full:Box N (Cap WholeB 5618) :=
     (exact_native_reg_cap_box_iff N six chart quota dual WholeB 5618
      (fun _ _ _ p=>Nat.le_trans (by decide : 13≤25) p.1) earlyEq quotaEq dualEq).mpr regular
   have old:Box O WholeB := oldB ((compatible (Cap WholeB 5618)).mpr full)
   have nativeAll:Box N WholeB := (compatible WholeB).mp old
   intro a b r p
   have base:WholeB a b r:=p.1.1.1.1.1.1
   exact nativeAll a b r base

/-- Exact generic external cap equivalence, with original nested scope projection
    supplied as a checked proof, not skipped. -/
theorem actual_external_original_cap_supplier (O B E:Pred)(R:Nat)
 (original_iff:Box O B↔Box O E)
 (sub:∀a b r,E a b r→Cap B R a b r):
 Box O (Cap B R)→Box O B := by
 intro h
 apply original_iff.mpr
 intro a b r p
 exact h a b r (sub a b r p)

#print axioms exact_reg_cap_commute
#print axioms exact_native_reg_cap_box_iff
#print axioms exact_native_A949_cap
#print axioms exact_native_B5618_cap
#print axioms actual_external_original_cap_supplier
end H3ExactNativeCapProofAlgebraDec28
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import H3ExactNativeCapProofAlgebraDec28
open H3ExactNativeCapProofAlgebraDec28
set_option pp.universes true

example (six chart quota dual B:Pred)(R a b r:Nat): Reg six chart quota dual (Cap B R) a b r ↔ Cap (Reg six chart quota dual B) R a b r := exact_reg_cap_commute six chart quota dual B R a b r
#check exact_reg_cap_commute
#print axioms exact_reg_cap_commute

example (N six chart quota dual B:Pred)(R:Nat)
 (lower:∀a b r,B a b r→13≤a)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S)): Box N (Cap B R) ↔ Box N (Cap (Reg six chart quota dual B) R) := exact_native_reg_cap_box_iff N six chart quota dual B R lower earlyEq quotaEq dualEq
#check exact_native_reg_cap_box_iff
#print axioms exact_native_reg_cap_box_iff

example (O N six chart quota dual:Pred)
 (compatible:∀S,Box O S↔Box N S)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S))
 (oldA:Box O (Cap WholeA 949)→Box O WholeA)
 (p94:N 13 13 94)(p267:N 22 23 267)(p122:N 15 15 122)(p212:N 19 21 212)(p143:N 14 19 143): Box N (CurrentA six chart quota dual) ↔ Box N (Cap (CurrentA six chart quota dual) 949) := exact_native_A949_cap O N six chart quota dual compatible earlyEq quotaEq dualEq oldA p94 p267 p122 p212 p143
#check exact_native_A949_cap
#print axioms exact_native_A949_cap

example (O N six chart quota dual parity:Pred)
 (compatible:∀S,Box O S↔Box N S)
 (earlyEq:∀S,Box N S↔Box N (Early six chart S))
 (quotaEq:∀S,(∀a b r,S a b r→13≤a)→(Box N S↔Box N (Quota quota S)))
 (dualEq:∀S,Box N S↔Box N (Dual dual S))
 (parityEq:∀S,Box N S↔Box N (Parity parity S))
 (oldB:Box O (Cap WholeB 5618)→Box O WholeB): Box N (CurrentB six chart quota dual parity) ↔ Box N (Cap (CurrentB six chart quota dual parity) 5618) := exact_native_B5618_cap O N six chart quota dual parity compatible earlyEq quotaEq dualEq parityEq oldB
#check exact_native_B5618_cap
#print axioms exact_native_B5618_cap

example (O B E:Pred)(R:Nat)
 (original_iff:Box O B↔Box O E)
 (sub:∀a b r,E a b r→Cap B R a b r): Box O (Cap B R)→Box O B := actual_external_original_cap_supplier O B E R original_iff sub
#check actual_external_original_cap_supplier
#print axioms actual_external_original_cap_supplier
AUDIT_EOF
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
/usr/bin/time -f 'type_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 - <<'PYTHON'
import re,json
s=open('type-axioms.log').read()
expected=set('H3ExactNativeCapProofAlgebraDec28.exact_reg_cap_commute H3ExactNativeCapProofAlgebraDec28.exact_native_reg_cap_box_iff H3ExactNativeCapProofAlgebraDec28.exact_native_A949_cap H3ExactNativeCapProofAlgebraDec28.exact_native_B5618_cap H3ExactNativeCapProofAlgebraDec28.actual_external_original_cap_supplier'.split())
allow={'propext','Classical.choice','Quot.sound'}
actual={}
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.S):
 n=m.group(1)
 if n not in expected: continue
 raw=m.group(3) or ''
 a={i.strip() for i in raw.split(',') if i.strip()}
 assert a<=allow,(n,a-allow)
 actual[n]=sorted(a)
assert set(actual)==expected,(set(actual),expected)
open('type-axioms.json','w').write(json.dumps(actual,indent=2)+'\n')
PYTHON
/usr/bin/time -f 'K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 90 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'CI_PURE_NATIVE_CAP_BOX_ALGEBRA=accepted; exact_types=5; standard3_only; independent_K; conditionals_requires_actual_native_and_external_supplied_terms; no_cut; no_root_acceptance\n'|tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log fixed-pins.log lean.version runtime-check.log standard-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-Native-A949-B5618-ACTUAL-Exact-Conditional-Box-Algebra-Pure-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
