#!/usr/bin/env bash
# New pure Init exact original two-way cyclic flow existence iff canonical prefix/min.
# This capsule performs no GitHub writes and proves no GridSpan or official-root cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-native-cyclic-flow-complete-dec28-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-flow.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCExactNativeCyclicFlowMinPrefixDec28R2
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=false lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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
cat > "$M.lean" <<'H3_SOURCE_EOF'
import Init

/- For the original two-way flow equations, a canonical nonnegative flow is
   equivalent to existence of any such flow. Index i is its true natural
   owner; prev wraps at zero. No geometry, rank, or official cut is claimed. -/
namespace RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2

def prev (n i : Nat) : Nat := if i=0 then n-1 else i-1

def cumPrefix (U Z : Nat→Nat) : Nat→Int
  | 0 => 0
  | k+1 => cumPrefix U Z k + (U k : Int) - (Z k : Int)

def floor (U Z : Nat→Nat) : Nat→Int
  | 0 => 0
  | k+1 => min (floor U Z k) (cumPrefix U Z (k+1))

def canonicalB (U Z : Nat→Nat) (n i : Nat) : Nat :=
  (cumPrefix U Z (i+1) - floor U Z n).toNat

def canonicalA (U Z : Nat→Nat) (n i : Nat) : Nat :=
  U i - canonicalB U Z n i

theorem prev_succ (n i : Nat) : prev n (i+1)=i := by
  simp [prev]

theorem prev_lt (n : Nat) (hn : 0<n) (i : Nat) (hi : i<n) : prev n i<n := by
  unfold prev
  split <;> omega

theorem floor_le_each_prefix (U Z : Nat→Nat) (n k : Nat) (hk : k≤n) :
    floor U Z n≤cumPrefix U Z k := by
  induction n generalizing k with
  | zero =>
    have eq : k=0 := by omega
    subst k
    exact Int.le_refl _
  | succ n ih =>
    change min (floor U Z n) (cumPrefix U Z (n+1))≤cumPrefix U Z k
    by_cases h : k≤n
    · exact Int.le_trans (Int.min_le_left _ _) (ih k h)
    · have eq : k=n+1 := by omega
      subst k
      exact Int.min_le_right _ _

theorem lower_bound_for_actual_floor (U Z : Nat→Nat) (lo : Int) (n : Nat)
    (h : ∀ k, k≤n → lo≤cumPrefix U Z k) : lo≤floor U Z n := by
  induction n with
  | zero =>
    exact h 0 (Nat.zero_le _)
  | succ n ih =>
    change lo≤min (floor U Z n) (cumPrefix U Z (n+1))
    exact Int.le_min.mpr ⟨ih (fun k hk=>h k (by omega)), h (n+1) (by omega)⟩

theorem prefix_from_the_same_actual_original_flow
    (n : Nat) (U Z A B : Nat→Nat)
    (su : ∀ i, i<n → A i+B i=U i)
    (rz : ∀ i, i<n → A i+B (prev n i)=Z i)
    (k : Nat) (hk : k≤n) :
    cumPrefix U Z k=(B (prev n k):Int)-(B (n-1):Int) := by
  induction k with
  | zero =>
    simp [cumPrefix,prev]
  | succ k ih =>
    have kt : k<n := by omega
    have old := ih (by omega)
    have s := su k kt
    have z := rz k kt
    change cumPrefix U Z k+(U k:Int)-(Z k:Int) =
      (B (prev n (k+1)):Int)-(B (n-1):Int)
    rw [old,prev_succ]
    omega

theorem actual_canonical_two_way_cycle_flow_from_any_original_solution
    (n : Nat) (hn : 0<n) (U Z A B : Nat→Nat)
    (su : ∀ i, i<n → A i+B i=U i)
    (rz : ∀ i, i<n → A i+B (prev n i)=Z i) :
    (∀ i, i<n → canonicalA U Z n i+canonicalB U Z n i=U i) ∧
    (∀ i, i<n → canonicalA U Z n i+canonicalB U Z n (prev n i)=Z i) ∧
    (∀ i, i<n → canonicalB U Z n i≤B i) := by
  have pe (k : Nat) (hk : k≤n) :=
    prefix_from_the_same_actual_original_flow n U Z A B su rz k hk
  have lower : -(B (n-1):Int)≤floor U Z n := by
    apply lower_bound_for_actual_floor
    intro k hk
    rw [pe k hk]
    omega
  have castB (i : Nat) (hi : i<n) :
      (canonicalB U Z n i:Int)=cumPrefix U Z (i+1)-floor U Z n := by
    have hf := floor_le_each_prefix U Z n (i+1) (by omega)
    exact Int.toNat_of_nonneg (by omega)
  have boundB (i : Nat) (hi : i<n) : canonicalB U Z n i≤B i := by
    have bc := castB i hi
    have p := pe (i+1) (by omega)
    rw [prev_succ] at p
    omega
  have boundU (i : Nat) (hi : i<n) : canonicalB U Z n i≤U i := by
    have bb := boundB i hi
    have ss := su i hi
    omega
  have diff (i : Nat) (hi : i<n) :
      cumPrefix U Z (i+1)-cumPrefix U Z (prev n i+1)=(U i:Int)-(Z i:Int) := by
    have hprev := prev_lt n hn i hi
    have p := pe i (by omega)
    have q := pe (prev n i+1) (by omega)
    rw [prev_succ] at q
    change cumPrefix U Z i+(U i:Int)-(Z i:Int)-cumPrefix U Z (prev n i+1) =
      (U i:Int)-(Z i:Int)
    omega
  refine ⟨?_,?_,boundB⟩
  · intro i hi
    unfold canonicalA
    exact Nat.sub_add_cancel (boundU i hi)
  · intro i hi
    have bc := castB i hi
    have bp := castB (prev n i) (prev_lt n hn i hi)
    have dd := diff i hi
    have ub := boundU i hi
    unfold canonicalA
    omega

theorem exact_original_two_way_cycle_flow_iff_canonical_min_prefix
    (n : Nat) (hn : 0<n) (U Z : Nat→Nat) :
    (∃ A B:Nat→Nat,
      (∀ i, i<n → A i+B i=U i) ∧
      (∀ i, i<n → A i+B (prev n i)=Z i)) ↔
    ((∀ i, i<n → canonicalA U Z n i+canonicalB U Z n i=U i) ∧
      (∀ i, i<n → canonicalA U Z n i+canonicalB U Z n (prev n i)=Z i)) := by
  constructor
  · intro h
    rcases h with ⟨A,B,su,rz⟩
    have g := actual_canonical_two_way_cycle_flow_from_any_original_solution n hn U Z A B su rz
    exact ⟨g.1,g.2.1⟩
  · intro h
    exact ⟨canonicalA U Z n,canonicalB U Z n,h⟩

end RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2
H3_SOURCE_EOF
cat > Audit.lean <<'H3_AUDIT_EOF'
import FBFCExactNativeCyclicFlowMinPrefixDec28R2

namespace HB3ExactCyclicFlowTypeAuditDec28
open RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2
example : Nat→Nat→Nat := prev
example : (Nat→Nat)→(Nat→Nat)→Nat→Int := cumPrefix
example : (Nat→Nat)→(Nat→Nat)→Nat→Int := floor
example : (Nat→Nat)→(Nat→Nat)→Nat→Nat→Nat := canonicalB
example : (Nat→Nat)→(Nat→Nat)→Nat→Nat→Nat := canonicalA
example : ∀n i:Nat, prev n (i+1)=i := prev_succ
example : ∀n:Nat, 0<n → ∀i:Nat, i<n → prev n i<n := prev_lt
example : ∀ (U Z:Nat→Nat) (n k:Nat), k≤n→floor U Z n≤cumPrefix U Z k :=
  floor_le_each_prefix
example : ∀ (U Z:Nat→Nat) (lo:Int) (n:Nat),
  (∀k,k≤n→lo≤cumPrefix U Z k)→lo≤floor U Z n :=
  lower_bound_for_actual_floor
example : ∀ (n:Nat) (U Z A B:Nat→Nat),
  (∀i,i<n→A i+B i=U i)→(∀i,i<n→A i+B (prev n i)=Z i)→
  ∀k,k≤n→cumPrefix U Z k=(B (prev n k):Int)-(B (n-1):Int) :=
  prefix_from_the_same_actual_original_flow
example : ∀ (n:Nat), 0<n→∀ (U Z A B:Nat→Nat),
  (∀i,i<n→A i+B i=U i)→(∀i,i<n→A i+B (prev n i)=Z i)→
  (∀i,i<n→canonicalA U Z n i+canonicalB U Z n i=U i) ∧
  (∀i,i<n→canonicalA U Z n i+canonicalB U Z n (prev n i)=Z i) ∧
  (∀i,i<n→canonicalB U Z n i≤B i) :=
  actual_canonical_two_way_cycle_flow_from_any_original_solution
example : ∀ (n:Nat), 0<n→∀ (U Z:Nat→Nat),
  (∃A B:Nat→Nat,(∀i,i<n→A i+B i=U i)∧(∀i,i<n→A i+B (prev n i)=Z i)) ↔
  ((∀i,i<n→canonicalA U Z n i+canonicalB U Z n i=U i) ∧
   (∀i,i<n→canonicalA U Z n i+canonicalB U Z n (prev n i)=Z i)) :=
  exact_original_two_way_cycle_flow_iff_canonical_min_prefix
end HB3ExactCyclicFlowTypeAuditDec28

#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.cumPrefix
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.cumPrefix
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalB
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalB
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalA
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalA
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_succ
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_succ
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_lt
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_lt
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor_le_each_prefix
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor_le_each_prefix
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.lower_bound_for_actual_floor
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.lower_bound_for_actual_floor
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prefix_from_the_same_actual_original_flow
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prefix_from_the_same_actual_original_flow
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.actual_canonical_two_way_cycle_flow_from_any_original_solution
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.actual_canonical_two_way_cycle_flow_from_any_original_solution
#check @RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.exact_original_two_way_cycle_flow_iff_canonical_min_prefix
#print axioms RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.exact_original_two_way_cycle_flow_iff_canonical_min_prefix
H3_AUDIT_EOF
cat > audit-decls.txt <<'H3_DECLS_EOF'
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.cumPrefix
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalB
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.canonicalA
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_succ
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prev_lt
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.floor_le_each_prefix
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.lower_bound_for_actual_floor
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.prefix_from_the_same_actual_original_flow
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.actual_canonical_two_way_cycle_flow_from_any_original_solution
RectangularH3.Backwards107.YearEnd.FBFCExactNativeCyclicFlowMinPrefixDec28R2.exact_original_two_way_cycle_flow_iff_canonical_min_prefix
H3_DECLS_EOF
printf '%s  %s\n' 887d5a57e8c2c91f0e9e662772ad47405680019dd56e959445320f7ee2ee6f9a "$M.lean" 506fb5f98eda05303ad2b98ea13eb83a6e4a94a783d84904c3c1696fae34c965 Audit.lean 40c30587a44639568a499c5ccf17ea6de415f10d1872acaebd2006cd3828b4fc audit-decls.txt | sha256sum -c - | tee input-check.log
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
printf 'CI_FBFC_cyclic_flow_complete=accepted; exact_types=12; kernel=independent; gridspan=not_claimed; root_cut=not_claimed; publication=none\n' | tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean audit-decls.txt strict.log type-axioms.log kernel.log strict.metrics type.metrics kernel.metrics axioms-verified.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log)
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
B=$(stat -c %s "$A")
DIG=$(sha256sum "$A" | cut -d' ' -f1)
if (( B > 1048576 )); then printf 'H3_ARTIFACT_TOO_LARGE %s %s %s\n' "$A" "$B" "$DIG"; exit 6; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$A" "$B" "$DIG"
base64 -w3000 "$A" | sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$DIG"
