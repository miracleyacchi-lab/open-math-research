#!/usr/bin/env bash
# Pure exact all-owner interval cycle iff one-state linear checker; no physical theorem recalculation.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-flex-integral-affine-endpoint-r1'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R2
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


cat > interval-parent-pin.json <<'PARENT'
{"commit":"3acb1cf9b84c00711bb64a8900e8ca3342fdef87","archive":"161702568550-H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt","archive_sha":"0d8772bfac75da443d877c0d2c1e16b15bdc6a1f7b4cc3693fa7c95dfe4ddc1a","name":"H3CompleteOriginalFlexCycleIntervalDec28R4","raw_sha":"7cfa29b530ba759ce94e2acb6e1645af956586b70a52c7d0ede839266a146730","source_sha":"0816498a868bbeea6c2f3f8734ff1ade98d0c01ecad42c9d2061a191f7712153"}
PARENT
python3 - <<'FETCH'|tee interval-parent-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib
p=json.load(open('interval-parent-pin.json'));H=lambda b:hashlib.sha256(b).hexdigest()
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'+p['archive']
with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 independently K accepted pure signed Flex cycle'}),timeout=60)as r:
 assert r.status==200;s=r.read(900000);assert len(s)<900000
b=base64.b64decode(b''.join(s.split()),validate=True);assert H(b)==p['archive_sha']
n=p['name'];sums=n+'.SHA256SUMS'
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 rows=[x.split('  ',1)for x in t.extractfile(sums).read().decode().splitlines()]
 assert len(rows)==15 and set(n for h,n in rows)==set(t.getnames())-{sums} and all(H(t.extractfile(n).read())==h for h,n in rows)
 assert 'FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted;' in t.extractfile(n+'.acceptance.log').read().decode()
 raw=t.extractfile(n+'.olean').read()
 assert H(raw)==p['raw_sha'] and H(t.extractfile(n+'.lean').read())==p['source_sha']
 pathlib.Path(n+'.olean').write_bytes(raw)
 print('ACTUAL_ACCEPTED_ORIGINAL_SIGNED_CYCLE_PARENT',n,len(raw),H(raw),len(rows),flush=True)
FETCH
cat > "$M.lean" <<'M_EOF'
import H3CompleteOriginalFlexCycleIntervalDec28R4

namespace H3CompleteOriginalFlexCycleIntervalDec28

/-- Exact integer rounding of a common-denominator convex combination:
    there is no separately rounded incoming flow. All original difference
    constraints with integral right-hand side survive the same floor. -/
theorem integral_floor_preserves_every_signed_difference
 {X Y D l h:Int}(hp:0<D)
 (hl:l*D≤Y-X)(hh:Y-X≤h*D):
 l≤Y/D-X/D ∧ Y/D-X/D≤h:=by
 have hn:D≠0:=by omega
 have low:X+l*D≤Y:=by omega
 have high:Y≤X+h*D:=by omega
 have a:=Int.ediv_le_ediv hp low
 have b:=Int.ediv_le_ediv hp high
 rw [Int.add_mul_ediv_right X l hn] at a
 rw [Int.add_mul_ediv_right X h hn] at b
 omega

/-- If the actual integer cap and both signed receiver bounds interpolate
    with the SAME weights, endpoint integral solutions give an integral
    solution throughout the whole affine segment. The closed wrap and the
    original cyclic owner labels are preserved. -/
theorem original_signed_cycle_integral_interpolation
 (n:Nat)(U0 l0 h0 U1 l1 h1 U lo hi:Nat→Int)
 (w0 w1:Int)(hw0:0≤w0)(hw1:0≤w1)(hp:0<w0+w1)
 (cap:∀i,U i*(w0+w1)=w0*U0 i+w1*U1 i)
 (low:∀i,lo i*(w0+w1)=w0*l0 i+w1*l1 i)
 (high:∀i,hi i*(w0+w1)=w0*h0 i+w1*h1 i)
 (e0:cycle U0 l0 h0 n)(e1:cycle U1 l1 h1 n):
 cycle U lo hi n:=by
 obtain ⟨x0,c0,nn0,k0,p0⟩:=e0
 obtain ⟨x1,c1,nn1,k1,p1⟩:=e1
 let y:=fun i:Nat=>w0*x0 i+w1*x1 i
 let x:=fun i:Nat=>y i/(w0+w1)
 have hn:w0+w1≠0:=by omega
 have ydiff(i:Nat):y (i+1)-y i=
     w0*(x0 (i+1)-x0 i)+w1*(x1 (i+1)-x1 i):=by
   dsimp [y]
   rw [Int.mul_sub,Int.mul_sub]
   omega
 have xnn (i:Nat)(a:0≤x0 i)(b:0≤x1 i):0≤x i:=by
   exact Int.ediv_nonneg (Int.add_nonneg (Int.mul_nonneg hw0 a) (Int.mul_nonneg hw1 b)) (by omega)
 have xcap (i j:Nat)(a:x0 i≤U0 j)(b:x1 i≤U1 j):x i≤U j:=by
   have q:Int.ediv (y i) (w0+w1)≤(U j*(w0+w1))/(w0+w1):=
     Int.ediv_le_ediv hp (by
       rw [cap j]
       exact Int.add_le_add
         (Int.mul_le_mul_of_nonneg_left a hw0)
         (Int.mul_le_mul_of_nonneg_left b hw1))
   rw [Int.mul_ediv_cancel (U j) hn] at q
   exact q
 refine ⟨x,?_,xnn 0 nn0 nn1,xcap 0 (n-1) k0 k1,?_⟩
 · simp [x,y,c0,c1]
 · intro i h
   have a:=p0 i h
   have b:=p1 i h
   refine ⟨xnn (i+1) a.1 b.1,xcap (i+1) i a.2.1 b.2.1,?_⟩
   have l:=Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left a.2.2.1 hw0)
      (Int.mul_le_mul_of_nonneg_left b.2.2.1 hw1)
   have u:=Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left a.2.2.2 hw0)
      (Int.mul_le_mul_of_nonneg_left b.2.2.2 hw1)
   rw [←low i,←ydiff i] at l
   rw [←high i,←ydiff i] at u
   exact integral_floor_preserves_every_signed_difference hp l u


/-- Every signed affine cap or transfer bound has the same exact numerator
    under interpolation. This is a ring identity, with no width hypothesis. -/
theorem affine_integer_common_denominator_identity (s k m0 m m1:Int):
 (s*m+k)*(m1-m0)=(m1-m)*(s*m0+k)+(m-m0)*(s*m1+k):=by
 simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add]
 simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 omega

def affineOwnerArray (s k:Nat→Int)(m:Int)(i:Nat):Int:=s i*m+k i

/-- Original cyclic variable-incoming budget is integrally convex in one
    affine phase (every owner cap and both signed bounds affine). Only
    endpoint solutions and the ordered parameter constraints are needed. -/
theorem original_signed_cycle_every_integer_in_affine_phase
 (n:Nat)(Us Uk Ls Lk Hs Hk:Nat→Int)(m0 m m1:Int)
 (h0:m0≤m)(h1:m≤m1)(h01:m0<m1)
 (e0:cycle (affineOwnerArray Us Uk m0) (affineOwnerArray Ls Lk m0) (affineOwnerArray Hs Hk m0) n)
 (e1:cycle (affineOwnerArray Us Uk m1) (affineOwnerArray Ls Lk m1) (affineOwnerArray Hs Hk m1) n):
 cycle (affineOwnerArray Us Uk m) (affineOwnerArray Ls Lk m) (affineOwnerArray Hs Hk m) n:=by
 let w0:=m1-m
 let w1:=m-m0
 have hsum:w0+w1=m1-m0:=by dsimp [w0,w1];omega
 have w0nn:0≤w0:=by dsimp [w0];omega
 have w1nn:0≤w1:=by dsimp [w1];omega
 have hp:0<w0+w1:=by rw [hsum];omega
 have id (s k:Nat→Int)(i:Nat):
   affineOwnerArray s k m i*(w0+w1)=
      w0*affineOwnerArray s k m0 i+w1*affineOwnerArray s k m1 i:=by
   rw [hsum]
   exact affine_integer_common_denominator_identity (s i) (k i) m0 m m1
 exact original_signed_cycle_integral_interpolation n
   (affineOwnerArray Us Uk m0) (affineOwnerArray Ls Lk m0) (affineOwnerArray Hs Hk m0)
   (affineOwnerArray Us Uk m1) (affineOwnerArray Ls Lk m1) (affineOwnerArray Hs Hk m1)
   (affineOwnerArray Us Uk m) (affineOwnerArray Ls Lk m) (affineOwnerArray Hs Hk m)
   w0 w1 w0nn w1nn hp (id Us Uk) (id Ls Lk) (id Hs Hk) e0 e1

end H3CompleteOriginalFlexCycleIntervalDec28
M_EOF
cat > "AuditM.lean" <<'AM_EOF'
import H3FlexOriginalSignedCycleIntegralInterpolationAcrossAffineOwnerArraysDec28R2
open H3CompleteOriginalFlexCycleIntervalDec28
example {X Y D l h:Int}(hp:0<D)(hl:l*D≤Y-X)(hh:Y-X≤h*D):
 l≤Y/D-X/D∧Y/D-X/D≤h :=
 integral_floor_preserves_every_signed_difference hp hl hh
example (n:Nat)(Us Uk Ls Lk Hs Hk:Nat→Int)(m0 m m1:Int)
 (h0:m0≤m)(h1:m≤m1)(h01:m0<m1)
 (e0:cycle (affineOwnerArray Us Uk m0) (affineOwnerArray Ls Lk m0) (affineOwnerArray Hs Hk m0) n)
 (e1:cycle (affineOwnerArray Us Uk m1) (affineOwnerArray Ls Lk m1) (affineOwnerArray Hs Hk m1) n):
 cycle (affineOwnerArray Us Uk m) (affineOwnerArray Ls Lk m) (affineOwnerArray Hs Hk m) n :=
 original_signed_cycle_every_integer_in_affine_phase n Us Uk Ls Lk Hs Hk m0 m m1 h0 h1 h01 e0 e1
#check @H3CompleteOriginalFlexCycleIntervalDec28.integral_floor_preserves_every_signed_difference
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.integral_floor_preserves_every_signed_difference
#check @H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_integral_interpolation
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_integral_interpolation
#check @H3CompleteOriginalFlexCycleIntervalDec28.affine_integer_common_denominator_identity
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.affine_integer_common_denominator_identity
#check @H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_every_integer_in_affine_phase
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_every_integer_in_affine_phase
AM_EOF
printf '%s  %s\n' eea5f607ee7d92a8bfc8de5248f10e0d91e4dfedc7944bc080e7d53841c607b9 "$M.lean" | sha256sum -c -
printf '%s  %s\n' ed7155d5abc861687170ce8ec3e2310911bb6a57ae33de9aa907e588217c8339 "AuditM.lean" | sha256sum -c -
T="$M"
AUD="AuditM.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['H3CompleteOriginalFlexCycleIntervalDec28.integral_floor_preserves_every_signed_difference', 'H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_integral_interpolation', 'H3CompleteOriginalFlexCycleIntervalDec28.affine_integer_common_denominator_identity', 'H3CompleteOriginalFlexCycleIntervalDec28.original_signed_cycle_every_integer_in_affine_phase'])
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
printf '%s\n' 'FBFC_FLEX_INTEGRAL_AFFINE_PHASE_ENDPOINT_TO_ALL_INTERMEDIATE_OWNER_CYCLES=accepted; four exact named types; independent_K; actual native affine formulas pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log interval-parent-pin.json interval-parent-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-Original-Signed-Cycle-Integral-Affine-Endpoint-All-Intermediate-Owners-Pure-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

