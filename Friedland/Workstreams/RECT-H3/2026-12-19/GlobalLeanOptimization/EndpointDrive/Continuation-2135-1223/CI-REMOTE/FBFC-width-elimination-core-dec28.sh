#!/usr/bin/env bash
# New, pure Init arithmetic for the original FB/FC two-donor physical core.
# This capsule performs no GitHub writes and proves no GridSpan or official-root cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-width-core-scalars-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-width.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCWidthCoreScalarsDec28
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

/- Scalar facts used by the native, existing two-receiver physical core.
   No bound on b is assumed. These statements do not assert GridSpan or an official cut. -/
namespace RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28

theorem packet_room_from_actual_core (M d : Nat)
    (h : 3 ≤ (M-3)/(d+1)) : 3*d+2 ≤ M := by
  have z : 3*(d+1) ≤ M-3 := (Nat.le_div_iff_mul_le (by omega : 0<d+1)).mp h
  omega

theorem reverse_width_from_actual_core (a b r m d M ell sg : Nat)
    (cell : r-b-d≤(b-M)*ell)
    (cash : 4*(m+1)+15*(a+30)+sg≤r-b-d) : M < b := by
  by_cases ok : M<b
  · exact ok
  · have z : b-M=0 := by omega
    rw [z,Nat.zero_mul] at cell
    omega

theorem native_degree_from_actual_width_and_low_defect (a b r m d M N ell sg : Nat)
    (cell : r-b-d≤(b-N)*ell)
    (cash : 4*(m+1)+15*(a+30)+sg≤r-b-d)
    (low : 0<2*m-b) (hM : m≤M) (hN : m≤N)
    (degree : d=M+N-b) : b-N+d=M := by
  have h : N<b := reverse_width_from_actual_core a b r m d N ell sg cell cash
  omega

theorem exact_all_native_owner_scalar_room_from_the_actual_core
    {a b r m : Nat} (M d dPrev ell sg : Fin a→Nat)
    (cnt : ∀ i, 3≤(M i-3)/(d i+1))
    (cell : ∀i, r-b-dPrev i≤(b-M i)*ell i)
    (cash : ∀i, 4*(m+1)+15*(a+30)+sg i≤r-b-dPrev i) :
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
  ⟨fun i=>packet_room_from_actual_core (M i) (d i) (cnt i),
    fun i=>Nat.le_of_lt (reverse_width_from_actual_core a b r m (dPrev i) (M i) (ell i) (sg i) (cell i) (cash i))⟩

end RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28
H3_SOURCE_EOF
cat > Audit.lean <<'H3_AUDIT_EOF'
import FBFCWidthCoreScalarsDec28

namespace HB3WidthExactTypeAuditDec28
open RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28
example : ∀ M d : Nat, 3≤(M-3)/(d+1) → 3*d+2≤M := packet_room_from_actual_core
example : ∀ a b r m d M ell sg : Nat,
  r-b-d≤(b-M)*ell → 4*(m+1)+15*(a+30)+sg≤r-b-d → M<b :=
  reverse_width_from_actual_core
example : ∀ a b r m d M N ell sg : Nat,
  r-b-d≤(b-N)*ell → 4*(m+1)+15*(a+30)+sg≤r-b-d →
  0<2*m-b → m≤M → m≤N → d=M+N-b → b-N+d=M :=
  native_degree_from_actual_width_and_low_defect
example {a b r m : Nat} : ∀ (M d dPrev ell sg : Fin a→Nat),
  (∀i,3≤(M i-3)/(d i+1)) →
  (∀i,r-b-dPrev i≤(b-M i)*ell i) →
  (∀i,4*(m+1)+15*(a+30)+sg i≤r-b-dPrev i) →
  (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
  exact_all_native_owner_scalar_room_from_the_actual_core
end HB3WidthExactTypeAuditDec28

#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.packet_room_from_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.packet_room_from_actual_core
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.native_degree_from_actual_width_and_low_defect
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.native_degree_from_actual_width_and_low_defect
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
H3_AUDIT_EOF
cat > audit-decls.txt <<'H3_DECLS_EOF'
RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.packet_room_from_actual_core
RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.native_degree_from_actual_width_and_low_defect
RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
H3_DECLS_EOF
printf '%s  %s\n' 948625deb56fda393c066c814774abe58bb24f11822883fc3d7c6ae1f316b892 "$M.lean" 8b10080ca986422055c1a5dcbfcee8ca33ab5dfb0e3699ff33b714a7eb84ce05 Audit.lean d9fc41a6ec517a24b2445b167147f7476e7fe4632fcf63da913c6f83f9c130c0 audit-decls.txt | sha256sum -c - | tee input-check.log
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
printf 'CI_FBFC_width_arithmetic=accepted; exact_types=4; kernel=independent; gridspan=not_claimed; root_cut=not_claimed; publication=none\n' | tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean audit-decls.txt strict.log type-axioms.log kernel.log strict.metrics type.metrics kernel.metrics axioms-verified.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log)
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
B=$(stat -c %s "$A")
DIG=$(sha256sum "$A" | cut -d' ' -f1)
if (( B > 1048576 )); then printf 'H3_ARTIFACT_TOO_LARGE %s %s %s\n' "$A" "$B" "$DIG"; exit 6; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$A" "$B" "$DIG"
base64 -w3000 "$A" | sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$DIG"
