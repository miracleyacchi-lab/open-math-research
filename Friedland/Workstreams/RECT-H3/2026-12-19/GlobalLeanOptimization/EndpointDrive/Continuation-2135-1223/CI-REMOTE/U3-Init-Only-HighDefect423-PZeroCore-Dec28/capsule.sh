#!/usr/bin/env bash
set -euo pipefail
umask 077
# Independent INIT-ONLY source capsule. No workflow, trigger, repo write, cache write, or external submission.
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
script_file=$(readlink -f "$0")
actual_script_sha=$(sha256sum "$script_file" | cut -d' ' -f1)
if [[ "$actual_script_sha" != "$CAPSULE_SHA" ]]; then echo 'ERROR capsule script SHA mismatch'; exit 70; fi
work=$(mktemp -d "$RUNNER_TEMP/h3-u3-init-only-defect423.XXXXXXXX")
mkdir -p "$work/runtime" "$work/result"
cd "$work"
lean_asset=lean-4.33.1-linux.tar.zst
lean_sha=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
# Fixed official toolchain reproduction, no arbitrary provider substitution.
curl --fail --silent --show-error --location --retry 2 --connect-timeout 30 --max-time 900   -o "$lean_asset" "https://github.com/leanprover/lean4/releases/download/v4.33.1/$lean_asset"
printf '%s  %s\n' "$lean_sha" "$lean_asset" | sha256sum -c - | tee "$work/result/runtime-archive-sha.log"
tar --zstd -xf "$lean_asset" -C "$work/runtime"
lean_fixed_bin="$work/runtime/lean-4.33.1-linux/bin"
test -x "$lean_fixed_bin/lean"; test -x "$lean_fixed_bin/leanchecker"
export PATH="$lean_fixed_bin:$PATH"
cd "$work/result"
export LEAN_PATH="$PWD" LEAN_KERNEL_PATH="$PWD" LEAN_NUM_THREADS=1
"$lean_fixed_bin/lean" --version | tee runtime-lean-version.txt
grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' runtime-lean-version.txt
cat > OriginalHighNonpayTheOld121GateOnANonBroadAxisBoundsEveryDefectAndEveryLargeWidthPaper661PZeroMarkBillDec28.lean <<'EXACT_FIXED_CORE_SOURCE'
import Init
namespace RectangularH3.Gale.HighNonpayFiniteDefectDec28

/-- The exact previously paid 121 b ≤ a*d chart, if genuinely missing
on the non-broad side, gives a uniform bound on d. No old chart rerun. -/
theorem actual_nonbroad_axis_and_true_nonhit_of_the_121_integer_gate_force_d_at_most_423
 {a b d:Nat}(dp:0<d)(narrow:2*b<7*(a-2))(miss:a*d<121*b):d≤423:=by
 have h:2*b<7*a:=by omega
 have first: (2*b)*d<(7*a)*d:=Nat.mul_lt_mul_of_pos_right h dp
 have second:7*(a*d)<7*(121*b):=Nat.mul_lt_mul_of_pos_left miss (by decide)
 have both:(2*d)*b<847*b:=by
  calc
   (2*d)*b=2*(d*b):=Nat.mul_assoc ..
   _=2*(b*d):=congrArg (fun n:Nat=>2*n) (Nat.mul_comm d b)
   _=(2*b)*d:=(Nat.mul_assoc ..).symm
   _<(7*a)*d:=first
   _=7*(a*d):=Nat.mul_assoc ..
   _<7*(121*b):=second
   _=847*b:=by rw [←Nat.mul_assoc]
 have h2:2*d<847:=Nat.lt_of_mul_lt_mul_right both
 omega

/-- For a *bounded actual defect* on sufficiently large original widths,
all V24 paper 6.61 original p=0 numeric constraints are automatic.
This does not assert a geometric supplier or GridSpan. -/
theorem actual_defect_five_through_423_at_b_at_least_179000_pays_every_paper_661_p_zero_integer_bill
 {a b d E:Nat}(ha:14≤a)(ab:a≤b)(hb:179000≤b)
 (hd:5≤d)(d423:d≤423)(mass:E=a+b-2+d):
 let m:=E/d;let s:=E%d
 d+2≤b ∧ 2≤min (a-3) (b-d-1) ∧ s<d ∧ s≤m ∧ d-s≤m-s+1 ∧ 2*m+1≤b := by
 intro m s
 have dp:0<d:=by omega
 have dd:d*d≤423*423:=Nat.mul_le_mul d423 d423
 have dE:d*d≤E:=by omega
 have dm:d≤m:=(Nat.le_div_iff_mul_le dp).mpr dE
 have sm:s<d:=Nat.mod_lt _ dp
 have md:m*d≤E:=Nat.div_mul_le_self E d
 have fm:m*5≤m*d:=Nat.mul_le_mul_left _ hd
 exact ⟨by omega,Nat.le_min.mpr ⟨by omega,by omega⟩,sm,by omega,by omega,by omega⟩

end RectangularH3.Gale.HighNonpayFiniteDefectDec28
EXACT_FIXED_CORE_SOURCE
cat > AuditExactHighNonpayFiniteDefect423AndEveryLargePZeroIntegerBillDec28.lean <<'EXACT_FIXED_TYPE_AUDIT'
import OriginalHighNonpayTheOld121GateOnANonBroadAxisBoundsEveryDefectAndEveryLargeWidthPaper661PZeroMarkBillDec28
open RectangularH3.Gale.HighNonpayFiniteDefectDec28
example {a b d:Nat}(dp:0<d)(narrow:2*b<7*(a-2))(miss:a*d<121*b):d≤423 :=
 actual_nonbroad_axis_and_true_nonhit_of_the_121_integer_gate_force_d_at_most_423 dp narrow miss
example {a b d E:Nat}(ha:14≤a)(ab:a≤b)(hb:179000≤b)(hd:5≤d)(d423:d≤423)(mass:E=a+b-2+d):
 let m:=E/d; let s:=E%d
 d+2≤b ∧ 2≤min (a-3) (b-d-1) ∧ s<d ∧ s≤m ∧ d-s≤m-s+1 ∧ 2*m+1≤b :=
 actual_defect_five_through_423_at_b_at_least_179000_pays_every_paper_661_p_zero_integer_bill ha ab hb hd d423 mass
#print axioms actual_nonbroad_axis_and_true_nonhit_of_the_121_integer_gate_force_d_at_most_423
#print axioms actual_defect_five_through_423_at_b_at_least_179000_pays_every_paper_661_p_zero_integer_bill
EXACT_FIXED_TYPE_AUDIT
printf '1c68745fb604cba708c7198beb4b44bcc9b910f664eae5f09b51e6485ba3c513  OriginalHighNonpayTheOld121GateOnANonBroadAxisBoundsEveryDefectAndEveryLargeWidthPaper661PZeroMarkBillDec28.lean\n800f51fa136ee6b865230d7ca01a5a02949dd68e81f6072dd484020266b2e0af  AuditExactHighNonpayFiniteDefect423AndEveryLargePZeroIntegerBillDec28.lean\n' > INPUT-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
m=OriginalHighNonpayTheOld121GateOnANonBroadAxisBoundsEveryDefectAndEveryLargeWidthPaper661PZeroMarkBillDec28
audit=AuditExactHighNonpayFiniteDefect423AndEveryLargePZeroIntegerBillDec28
# Keep complete finite output logs; error is a real frontend failure, not a passed proof.
if ! /usr/bin/time -v timeout 300 "$lean_fixed_bin/lean" -j1 -M1500 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > STRICT.log 2>&1; then cat STRICT.log; exit 71; fi
test -s "$m.olean"
if ! /usr/bin/time -v timeout 300 "$lean_fixed_bin/lean" -j1 -M1500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$audit.lean" > TYPE-AXIOM.log 2>&1; then cat TYPE-AXIOM.log; exit 72; fi
python3 - <<'AXIOM_CHECK'
import re,json
from pathlib import Path
ns='RectangularH3.Gale.HighNonpayFiniteDefectDec28.'
expected={ns+'actual_nonbroad_axis_and_true_nonhit_of_the_121_integer_gate_force_d_at_most_423', ns+'actual_defect_five_through_423_at_b_at_least_179000_pays_every_paper_661_p_zero_integer_bill'}
allowed={'propext','Classical.choice','Quot.sound'}
s=Path('TYPE-AXIOM.log').read_text()
assert 'sorryAx' not in s
found={}
for a,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 assert a not in found,a
 v=[x.strip() for x in body.split(',') if x.strip()];assert set(v)<=allowed,(a,v)
 found[a]=v
for a in re.findall(r"'([^']+)' does not depend on any axioms",s):
 assert a not in found,a
 found[a]=[]
assert set(found)==expected,(set(found),expected)
Path('EXACT-TWO-TYPES-STANDARD-AXIOM-AUDIT.json').write_text(json.dumps({'type_examples_compiled':2,'theorems':found,'allowed':sorted(allowed)},indent=2)+'\n')
AXIOM_CHECK
if ! /usr/bin/time -v timeout 300 "$lean_fixed_bin/leanchecker" -v "$m" > INDEPENDENT-K.log 2>&1; then cat INDEPENDENT-K.log; exit 73; fi
grep -F "replaying $m" INDEPENDENT-K.log
printf '%s  %s\n' "$actual_script_sha" "$CAPSULE_PATH" > CAPSULE-PIN.txt
printf '%s\n%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" >> CAPSULE-PIN.txt
cat > VERIFICATION-STATUS.txt <<'VERIFIED'
Fixed official Lean4.33.1 runtime SHA checked; standard Init only. Ordinary strict exit0. Exact two type examples, named per-theorem allowed-axiom audit success. Independent leanchecker exit0. New two pure arithmetic lemmas only; no original W193 scope bridge accepted, no GridSpan/full input claim, no old proof rerun. Mathlib fixed pin 0df444a360eaa60ab8c11dca51a86af692955474 not imported by this Init-only capsule.
VERIFIED
sha256sum "$m.lean" "$m.olean" "$audit.lean" INPUT-SHA256SUMS STRICT.log TYPE-AXIOM.log INDEPENDENT-K.log runtime-archive-sha.log runtime-lean-version.txt EXACT-TWO-TYPES-STANDARD-AXIOM-AUDIT.json CAPSULE-PIN.txt VERIFICATION-STATUS.txt > SHA256SUMS
outname=H3-Actual-Init-Only-Two-Exact-High-Nonpay-Defect-423-And-Large-PZero-Core-Remote-Strict-Type-K-Dec28.tar.xz
artifact="$work/$outname"
tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS; printf 'SHA256SUMS\n')
bytes=$(wc -c < "$artifact")
sha=$(sha256sum "$artifact" | cut -d' ' -f1)
if (( bytes>1048576 )); then printf 'H3_ARTIFACT_TOO_LARGE %s %s %s\n' "$outname" "$bytes" "$sha"; exit 74; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$outname" "$bytes" "$sha"
base64 -w 3000 "$artifact" | sed 's/^/H3_ARTIFACT_CHUNK /'
printf '\nH3_ARTIFACT_END %s\n' "$sha"
