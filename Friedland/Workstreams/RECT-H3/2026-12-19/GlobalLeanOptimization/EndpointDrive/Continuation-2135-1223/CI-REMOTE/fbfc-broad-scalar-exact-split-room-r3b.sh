#!/usr/bin/env bash
# Pure exact native cap algebra; hypotheses remain explicit until genuine kernel attachment.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-broad-scalar-exact-split-room-r3b'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=H3BroadOriginalTwoLiteActualScalarRoomDec28R4b
N=H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4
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


cat > "$M.lean" <<'ROOM_EOF'
import Init
namespace H3BroadOriginalTwoLiteScalarNoWidthDec28

/-- Scalar conditions sufficient for the actual two-consecutive-receiver
    integer construction. No fixed a,b,t, no width assumption and no artificial
    D<14. Existing V24 fluxBox will supply the original base and exact balance.
    We do NOT reprove the physical Grid theorem. -/
theorem real_all_owner_scalar_and_flow_conditions
 {n b c r m dLo dHi A S:Nat}
 (M d sg U Z:Fin n→Nat)(N P:Fin n→Fin n)
 (own:∀i,m≤M i∧M i≤m+1)
 (deg:∀i,dLo≤d i∧d i≤dHi)
 (slack:∀i,sg i≤S)
 (mlo:b≤2*m)(mhi:m+1≤b)
 (pos:0<dLo)
 (markRoom:3*dHi+2≤m)
 (seatRoom:3*dHi+1≤c-b)
 (cell:r-b-dLo≤(b-(m+1))*(c-b-dHi))
 (cash:2*(m+1)+(c-b-dLo-1)*dHi+S≤r-b-dHi)
 (flowBound:A≤m*dLo)
 (Ueq:∀i,U i=M i*d i)
 (Zeq:∀i,Z i=(b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i)))
 (flux:∃ base:Fin n→Nat,
    (∀i,base i≤A) ∧ ∀i,M i*d i+base (P i)+(r-b-d (N i))=
       (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i))):
 (∀i,2*d i+1≤c-b-d (P (N (N i))) ∧ 2*d i+1≤c-b-d (P (N (N (N i))))) ∧
 b≤2*m ∧ m+1≤b ∧
 (∃base:Fin n→Nat,(∀i,base i≤U i)∧∀i,base i+Z i=base (P i)+U i) ∧
 ∀g,let e:=c-b-d (P g)
      let cells:=r-b-d (P g)
      (0<d g∧3*d g+2≤M g) ∧ 1≤e∧cells≤(b-M g)*e∧
      M (P (P g))+M (P (P (P g)))+
      (e-1)*max (d (P (P g))) (d (P (P (P g))))+sg g≤cells := by
 have seatAll (i j:Fin n):2*d i+1≤c-b-d j := by
   have h:=deg i
   have k:=deg j
   omega
 have cellAll (i j:Fin n):r-b-d j≤(b-M i)*(c-b-d j) := by
   have h:=deg j
   have q:=own i
   exact Nat.le_trans (show r-b-d j≤r-b-dLo by omega)
     (Nat.le_trans cell (Nat.mul_le_mul (by omega) (by omega)))
 obtain ⟨base,bd,fl⟩:=flux
 refine ⟨fun i=>⟨seatAll _ _,seatAll _ _⟩,mlo,mhi,⟨base,?_,?_⟩,?_⟩
 · intro i
   rw [Ueq]
   exact Nat.le_trans (bd i) (Nat.le_trans flowBound (Nat.mul_le_mul (own i).1 (deg i).1))
 · intro i
   rw [Ueq,Zeq]
   have h:=fl i
   have k:=cellAll (N (N i)) (N i)
   omega
 · intro g
   dsimp only
   have gd:=deg g
   have dp:=deg (P g)
   have gm:=own g
   have x:=own (P (P g))
   have y:=own (P (P (P g)))
   have s:=slack g
   have cap:max (d (P (P g))) (d (P (P (P g))))≤dHi:=
     Nat.max_le_of_le_of_le (deg (P (P g))).2 (deg (P (P (P g)))).2
   have pay:(c-b-d (P g)-1)*max (d (P (P g))) (d (P (P (P g))))≤(c-b-dLo-1)*dHi:=
     Nat.mul_le_mul (by omega) cap
   exact ⟨⟨by omega,by omega⟩,by omega,cellAll g (P g),by omega⟩

#print axioms real_all_owner_scalar_and_flow_conditions
end H3BroadOriginalTwoLiteScalarNoWidthDec28
ROOM_EOF
cat > "AuditRoom.lean" <<'AR_EOF'
import H3BroadOriginalTwoLiteActualScalarRoomDec28R4b
open H3BroadOriginalTwoLiteScalarNoWidthDec28
example {n b c r m dLo dHi A S:Nat}
 (M d sg U Z:Fin n→Nat)(N P:Fin n→Fin n)
 (own:∀i,m≤M i∧M i≤m+1)
 (deg:∀i,dLo≤d i∧d i≤dHi)
 (slack:∀i,sg i≤S)
 (mlo:b≤2*m)(mhi:m+1≤b)
 (pos:0<dLo)
 (markRoom:3*dHi+2≤m)
 (seatRoom:3*dHi+1≤c-b)
 (cell:r-b-dLo≤(b-(m+1))*(c-b-dHi))
 (cash:2*(m+1)+(c-b-dLo-1)*dHi+S≤r-b-dHi)
 (flowBound:A≤m*dLo)
 (Ueq:∀i,U i=M i*d i)
 (Zeq:∀i,Z i=(b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i)))
 (flux:∃ base:Fin n→Nat,
    (∀i,base i≤A) ∧ ∀i,M i*d i+base (P i)+(r-b-d (N i))=
       (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i))):
 (∀i,2*d i+1≤c-b-d (P (N (N i))) ∧ 2*d i+1≤c-b-d (P (N (N (N i))))) ∧
 b≤2*m ∧ m+1≤b ∧
 (∃base:Fin n→Nat,(∀i,base i≤U i)∧∀i,base i+Z i=base (P i)+U i) ∧
 ∀g,let e:=c-b-d (P g)
      let cells:=r-b-d (P g)
      (0<d g∧3*d g+2≤M g) ∧ 1≤e∧cells≤(b-M g)*e∧
      M (P (P g))+M (P (P (P g)))+
      (e-1)*max (d (P (P g))) (d (P (P (P g))))+sg g≤cells :=
 real_all_owner_scalar_and_flow_conditions M d sg U Z N P own deg slack mlo mhi pos markRoom seatRoom cell cash flowBound Ueq Zeq flux

#check @real_all_owner_scalar_and_flow_conditions
#print axioms real_all_owner_scalar_and_flow_conditions
AR_EOF
cat > "$N.lean" <<'FLOOR_EOF'
import Init
namespace H3BroadOriginalTwoLiteScalarNoWidthDec28

/-- Exact quotient-difference bounds for arbitrary start/length, not using a
    scan of owners. In the original ruler use x=i*r, y=2*r to obtain the
    true adjacent-degree interval floor(2r/a) to ceil(2r/a), width at most one. -/
theorem floor_difference_exact_floor_ceil {a x y:Nat}(ha:0<a):
 y/a≤(x+y)/a-x/a ∧ (x+y)/a-x/a≤(y+a-1)/a := by
 have lo:x/a+y/a≤(x+y)/a:=Nat.div_add_div_le_add_div
 let k:Nat:=(y+a-1)/a
 have ycap:y≤k*a:=by
   have z:=Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((y+a-1)/a)) ha
   rw [Nat.succ_mul] at z
   change y+a-1<k*a+a at z
   omega
 have xcap:x<(x/a+1)*a:=Nat.lt_mul_of_div_lt (Nat.lt_succ_self (x/a)) ha
 have bound:x+y<(x/a+k+1)*a:=by
   rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
   rw [Nat.add_mul,Nat.one_mul] at xcap
   omega
 have high: (x+y)/a<x/a+k+1:=(Nat.div_lt_iff_lt_mul ha).mpr bound
 constructor
 · omega
 · change (x+y)/a-x/a≤k
   have hle:(x+y)/a≤x/a+k:=Nat.le_of_lt_succ high
   exact Nat.sub_le_iff_le_add'.mpr hle

end H3BroadOriginalTwoLiteScalarNoWidthDec28
FLOOR_EOF
cat > "AuditFloor.lean" <<'AF_EOF'
import H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4
open H3BroadOriginalTwoLiteScalarNoWidthDec28
example {a x y:Nat}(ha:0<a):
 y/a≤(x+y)/a-x/a ∧ (x+y)/a-x/a≤(y+a-1)/a :=
 floor_difference_exact_floor_ceil ha

#check @floor_difference_exact_floor_ceil
#print axioms floor_difference_exact_floor_ceil
AF_EOF
printf '%s  %s\n' 5fb99fc4ee4aded5d90f130c794e3131f703af40d384da65e97198efac76f25c "$M.lean" | sha256sum -c -
printf '%s  %s\n' 5d8f0c2c666615ecbdc6a3b2494c81ceab0f03fd7cb198764ba473fc82cb711c "$N.lean" | sha256sum -c -
printf '%s  %s\n' 25b107467b2d9c57626e53ebe15a2167d93b9f9bea7eb99d5ee86f3954927736 "AuditRoom.lean" | sha256sum -c -
printf '%s  %s\n' f32dd442bc5b0e705da844afb4be7e28192d554d4ba24ea27908681a29143168 "AuditFloor.lean" | sha256sum -c -
T="$M"
AUD="AuditRoom.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['H3BroadOriginalTwoLiteScalarNoWidthDec28.real_all_owner_scalar_and_flow_conditions'])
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
printf '%s\n' 'FBFC_BROAD_SCALAR_ROOM=accepted; exact_one_named_type_and_independent_K; native_V24Flux_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-Exact-Independent-All-Owner-TwoLite-Scalar-Room-Without-Width-Strict-Type-Independent-K-Dec28R3.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

T="$N"
AUD="AuditFloor.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['H3BroadOriginalTwoLiteScalarNoWidthDec28.floor_difference_exact_floor_ceil'])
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
printf '%s\n' 'FBFC_BROAD_SCALAR_FLOOR_DEGREE=accepted; exact_one_named_type_and_independent_K; native_V24Flux_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-Exact-Sharp-Adjacent-Degree-Floor-Ceil-Independent-Pure-Strict-Type-Independent-K-Dec28R3.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

