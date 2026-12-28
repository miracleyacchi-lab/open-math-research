#!/usr/bin/env bash
# Pure exact all-owner interval cycle iff one-state linear checker; no physical theorem recalculation.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-flex-complete-linear-interval-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=H3CompleteOriginalFlexCycleIntervalDec28R4
N=H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3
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


cat > "$M.lean" <<'M_EOF'
import Init

namespace H3CompleteOriginalFlexCycleIntervalDec28

/-- Actual signed consecutive transfer bounds. x(0) is the true wrap mark and
    x(i+1) is the physical outgoing B_i, never independently chosen per receiver. -/
def reachLo (lo:Nat→Int)(s:Int):Nat→Int
| 0=>s
| k+1=>max 0 (reachLo lo s k+lo k)

def reachHi (U hi:Nat→Int)(s:Int):Nat→Int
| 0=>s
| k+1=>min (U k) (reachHi U hi s k+hi k)

def path (U lo hi:Nat→Int)(n:Nat)(x:Nat→Int):Prop:=
 ∀i,i<n→0≤x (i+1)∧x (i+1)≤U i∧lo i≤x (i+1)-x i∧x (i+1)-x i≤hi i

theorem path_bounds (U lo hi:Nat→Int)(n:Nat)(x:Nat→Int)
 (h:path U lo hi n x)(s:Int)(xs:x 0=s)(k:Nat)(hk:k≤n):
 reachLo lo s k≤x k∧x k≤reachHi U hi s k:=by
 induction k with
 | zero=>simp [reachLo,reachHi,xs]
 | succ k ih=>
   have b:=ih (by omega)
   have q:=h k (by omega)
   change max 0 (reachLo lo s k+lo k)≤x (k+1) ∧ x (k+1)≤min (U k) (reachHi U hi s k+hi k)
   omega

/-- Exact interval preimage. Saturated subtraction cannot accept an empty
    interval; all quantities are signed integers. -/
theorem inverse_step_exists {l u lo hi U y:Int}
 (hlu:l≤u)(hstep:lo≤hi)
 (yl:max 0 (l+lo)≤y)(yh:y≤min U (u+hi)):
 ∃x:Int,l≤x∧x≤u∧lo≤y-x∧y-x≤hi:=by
 refine ⟨max l (y-hi),?_⟩
 omega

theorem path_exists_from_prefix_intervals
 (U lo hi:Nat→Int)(n:Nat)(s y:Int)
 (step:∀i,i<n→lo i≤hi i)
 (valid:∀k,k≤n→reachLo lo s k≤reachHi U hi s k)
 (yl:reachLo lo s n≤y)(yh:y≤reachHi U hi s n):
 ∃x:Nat→Int,x 0=s∧x n=y∧path U lo hi n x:=by
 induction n generalizing y with
 | zero=>
   have sy:s=y:=by simpa [reachLo,reachHi] using Int.le_antisymm yl yh
   refine ⟨fun _=>s,rfl,sy,?_⟩
   intro i h
   omega
 | succ n ih=>
   have l: max 0 (reachLo lo s n+lo n)≤y:=yl
   have u: y≤min (U n) (reachHi U hi s n+hi n):=yh
   obtain ⟨v,vl,vu,qlo,qhi⟩:=inverse_step_exists (valid n (by omega)) (step n (by omega)) l u
   obtain ⟨x,xs,xn,hx⟩:=ih (y:=v) (fun i h=>step i (by omega)) (fun k h=>valid k (by omega)) vl vu
   let z:=fun i:Nat=>if i=n+1 then y else x i
   refine ⟨z,?_,?_,?_⟩
   · simp [z,xs]
   · simp [z]
   · intro i h
     by_cases e:i=n
     · subst i
       have z₀:z n=v:=by simp [z,xn]
       have z₁:z (n+1)=y:=by simp [z]
       rw [z₀,z₁]
       exact ⟨by omega,by omega,qlo,qhi⟩
     · have small:i<n:=by omega
       have old:=hx i small
       have zi:z i=x i:=by simp [z,show i≠n+1 by omega]
       have zj:z (i+1)=x (i+1):=by
         change (if i+1=n+1 then y else x (i+1))=x (i+1)
         rw [if_neg (by omega : i+1≠n+1)]
       rw [zi,zj]
       exact old

def sum (f:Nat→Int):Nat→Int
|0=>0
|k+1=>sum f k+f k

def constLo (lo:Nat→Int):Nat→Int
|0=>0
|k+1=>max 0 (constLo lo k+lo (k+1))
def constHi (U hi:Nat→Int):Nat→Int
|0=>U 0
|k+1=>min (U (k+1)) (constHi U hi k+hi (k+1))

-- Symbolic start variable occurs only by one translation.
theorem symbolic_reachLo (lo:Nat→Int)(s:Int)(i:Nat):
 reachLo lo s (i+1)=max (constLo lo i) (s+sum lo (i+1)):=by
 induction i with
 | zero=>simp [reachLo,constLo,sum]
 | succ i ih=>
   change max 0 (reachLo lo s (i+1)+lo (i+1))=
      max (max 0 (constLo lo i+lo (i+1))) (s+(sum lo (i+1)+lo (i+1)))
   rw [ih]
   omega

theorem symbolic_reachHi (U hi:Nat→Int)(s:Int)(i:Nat):
 reachHi U hi s (i+1)=min (constHi U hi i) (s+sum hi (i+1)):=by
 induction i with
 | zero=>simp [reachHi,constHi,sum]
 | succ i ih=>
   change min (U (i+1)) (reachHi U hi s (i+1)+hi (i+1))=
      min (min (U (i+1)) (constHi U hi i+hi (i+1))) (s+(sum hi (i+1)+hi (i+1)))
   rw [ih]
   omega

theorem exact_prefix_nonempty_symbolic
 (U lo hi:Nat→Int)(s:Int)(i:Nat):
 reachLo lo s (i+1)≤reachHi U hi s (i+1) ↔
 constLo lo i≤constHi U hi i∧sum lo (i+1)≤sum hi (i+1)∧
 constLo lo i-sum hi (i+1)≤s∧s≤constHi U hi i-sum lo (i+1):=by
 rw [symbolic_reachLo,symbolic_reachHi]
 omega

theorem exact_wrap_symbolic
 (U lo hi:Nat→Int)(s:Int)(i:Nat):
 (reachLo lo s (i+1)≤s∧s≤reachHi U hi s (i+1)) ↔
 constLo lo i≤s∧s≤constHi U hi i∧sum lo (i+1)≤0∧0≤sum hi (i+1):=by
 rw [symbolic_reachLo,symbolic_reachHi]
 omega

def startLowerFold (U lo hi:Nat→Int)(n:Nat):Nat→Int
 |0=>0
 |k+1=>max (startLowerFold U lo hi n k) (constLo lo k-sum hi (k+1))

def startUpperFold (U lo hi:Nat→Int)(n:Nat):Nat→Int
 |0=>U (n-1)
 |k+1=>min (startUpperFold U lo hi n k) (constHi U hi k-sum lo (k+1))

theorem exact_lower_fold (U lo hi:Nat→Int)(n k:Nat)(s:Int):
 startLowerFold U lo hi n k≤s ↔ 0≤s∧∀i,i<k→constLo lo i-sum hi (i+1)≤s:=by
 induction k with
 | zero=>simp [startLowerFold]
 | succ k ih=>
   constructor
   · intro h
     have old:startLowerFold U lo hi n k≤s:=by
       change max (startLowerFold U lo hi n k) (constLo lo k-sum hi (k+1))≤s at h
       omega
     have last:constLo lo k-sum hi (k+1)≤s:=by
       change max (startLowerFold U lo hi n k) (constLo lo k-sum hi (k+1))≤s at h
       omega
     refine ⟨(ih.mp old).1,?_⟩
     intro i h
     by_cases e:i=k
     · simpa [e] using last
     · exact (ih.mp old).2 i (by omega)
   · intro h
     have old:=ih.mpr ⟨h.1,fun i hi=>h.2 i (by omega)⟩
     have last:=h.2 k (by omega)
     change max (startLowerFold U lo hi n k) (constLo lo k-sum hi (k+1))≤s
     omega

theorem exact_upper_fold (U lo hi:Nat→Int)(n k:Nat)(s:Int):
 s≤startUpperFold U lo hi n k ↔ s≤U (n-1)∧∀i,i<k→s≤constHi U hi i-sum lo (i+1):=by
 induction k with
 | zero=>simp [startUpperFold]
 | succ k ih=>
   constructor
   · intro h
     have old:s≤startUpperFold U lo hi n k:=by
       change s≤min (startUpperFold U lo hi n k) (constHi U hi k-sum lo (k+1)) at h
       omega
     have last:s≤constHi U hi k-sum lo (k+1):=by
       change s≤min (startUpperFold U lo hi n k) (constHi U hi k-sum lo (k+1)) at h
       omega
     refine ⟨(ih.mp old).1,?_⟩
     intro i h
     by_cases e:i=k
     · simpa [e] using last
     · exact (ih.mp old).2 i (by omega)
   · intro h
     have old:=ih.mpr ⟨h.1,fun i hi=>h.2 i (by omega)⟩
     have last:=h.2 k (by omega)
     change s≤min (startUpperFold U lo hi n k) (constHi U hi k-sum lo (k+1))
     omega

def startLo (U lo hi:Nat→Int)(n:Nat):Int:=
 max (startLowerFold U lo hi n n) (constLo lo (n-1))
def startHi (U lo hi:Nat→Int)(n:Nat):Int:=
 min (startUpperFold U lo hi n n) (constHi U hi (n-1))

def criterion (U lo hi:Nat→Int)(n:Nat):Prop:=
 (∀i,i<n→lo i≤hi i∧constLo lo i≤constHi U hi i∧sum lo (i+1)≤sum hi (i+1))∧
 sum lo n≤0∧0≤sum hi n∧startLo U lo hi n≤startHi U lo hi n

def cycle (U lo hi:Nat→Int)(n:Nat):Prop:=
 ∃x:Nat→Int,x 0=x n∧0≤x 0∧x 0≤U (n-1)∧path U lo hi n x

theorem actual_arbitrary_original_interval_cycle_iff_single_start_interval
 (U lo hi:Nat→Int)(n:Nat)(hn:0<n):
 cycle U lo hi n↔criterion U lo hi n:=by
 constructor
 · intro h
   obtain ⟨x,closed,zero,cap,hx⟩:=h
   let s:=x 0
   have b (i:Nat)(h:i<n):=path_bounds U lo hi n x hx s rfl (i+1) (by omega)
   have all (i:Nat)(h:i<n):= (exact_prefix_nonempty_symbolic U lo hi s i).mp
       (Int.le_trans (b i h).1 (b i h).2)
   obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: n≠0)
   have bb:=path_bounds U lo hi n x hx s rfl n (Nat.le_refl n)
   have ws:reachLo lo s (k+1)≤s∧s≤reachHi U hi s (k+1):=by
     have e:x n=s:=closed.symm
     rw [e,eq] at bb
     exact bb
   have wrap:=(exact_wrap_symbolic U lo hi s k).mp ws
   have lower:startLowerFold U lo hi n n≤s:=(exact_lower_fold U lo hi n n s).mpr
     ⟨zero,fun i h=>(all i h).2.2.1⟩
   have upper:s≤startUpperFold U lo hi n n:=(exact_upper_fold U lo hi n n s).mpr
     ⟨cap,fun i h=>(all i h).2.2.2⟩
   have kEq:n-1=k:=by omega
   refine ⟨?_,?_,?_,?_⟩
   · intro i h
     have hstep:=hx i h
     exact ⟨by omega,(all i h).1,(all i h).2.1⟩
   · simpa [eq] using wrap.2.2.1
   · simpa [eq] using wrap.2.2.2
   · unfold startLo startHi
     rw [kEq]
     omega
 · intro h
   let s:=startLo U lo hi n
   have upper:s≤startUpperFold U lo hi n n:=by
     have w:=h.2.2.2
     change max (startLowerFold U lo hi n n) (constLo lo (n-1))≤min (startUpperFold U lo hi n n) (constHi U hi (n-1)) at w
     change max (startLowerFold U lo hi n n) (constLo lo (n-1))≤startUpperFold U lo hi n n
     omega
   have lower:startLowerFold U lo hi n n≤s:=by
     dsimp [s,startLo]
     omega
   have lowAll:=(exact_lower_fold U lo hi n n s).mp lower
   have hiAll:=(exact_upper_fold U lo hi n n s).mp upper
   have valid (k:Nat)(hk:k≤n):reachLo lo s k≤reachHi U hi s k:=by
     cases k with
     | zero=>simp [reachLo,reachHi]
     | succ k=>
       have kt:k<n:=by omega
       exact (exact_prefix_nonempty_symbolic U lo hi s k).mpr
         ⟨(h.1 k kt).2.1,(h.1 k kt).2.2,lowAll.2 k kt,hiAll.2 k kt⟩
   obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
   have ke:n-1=k:=by omega
   have lowC:constLo lo k≤s:=by
     dsimp [s,startLo]
     rw [ke]
     omega
   have highC:s≤constHi U hi k:=by
     have w:=h.2.2.2
     unfold startHi at w
     change s≤min (startUpperFold U lo hi n n) (constHi U hi (n-1)) at w
     rw [ke] at w
     omega
   have wrap:(reachLo lo s (k+1)≤s∧s≤reachHi U hi s (k+1)):=
     (exact_wrap_symbolic U lo hi s k).mpr
       ⟨lowC,highC,by simpa [eq] using h.2.1,by simpa [eq] using h.2.2.1⟩
   obtain ⟨x,x0,xn,px⟩:=path_exists_from_prefix_intervals U lo hi n s s
      (fun i hi=>(h.1 i hi).1) valid (by simpa [eq] using wrap.1) (by simpa [eq] using wrap.2)
   refine ⟨x,Eq.trans x0 xn.symm,?_,?_,px⟩
   · rw [x0]
     exact lowAll.1
   · rw [x0]
     exact hiAll.1

end H3CompleteOriginalFlexCycleIntervalDec28
M_EOF
cat > "AuditM.lean" <<'AM_EOF'
import H3CompleteOriginalFlexCycleIntervalDec28R4
open H3CompleteOriginalFlexCycleIntervalDec28
example (U lo hi:Nat→Int)(n:Nat)(hn:0<n):
 cycle U lo hi n↔criterion U lo hi n :=
 actual_arbitrary_original_interval_cycle_iff_single_start_interval U lo hi n hn
example (U lo hi:Nat→Int)(n:Nat)(s y:Int)
 (step:∀i,i<n→lo i≤hi i)
 (valid:∀k,k≤n→reachLo lo s k≤reachHi U hi s k)
 (yl:reachLo lo s n≤y)(yh:y≤reachHi U hi s n):
 ∃x:Nat→Int,x 0=s∧x n=y∧path U lo hi n x :=
 path_exists_from_prefix_intervals U lo hi n s y step valid yl yh
example (U lo hi:Nat→Int)(s:Int)(i:Nat):
 reachLo lo s (i+1)≤reachHi U hi s (i+1) ↔
 constLo lo i≤constHi U hi i∧sum lo (i+1)≤sum hi (i+1)∧
 constLo lo i-sum hi (i+1)≤s∧s≤constHi U hi i-sum lo (i+1) :=
 exact_prefix_nonempty_symbolic U lo hi s i
#check @H3CompleteOriginalFlexCycleIntervalDec28.path_bounds
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.path_bounds
#check @H3CompleteOriginalFlexCycleIntervalDec28.inverse_step_exists
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.inverse_step_exists
#check @H3CompleteOriginalFlexCycleIntervalDec28.path_exists_from_prefix_intervals
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.path_exists_from_prefix_intervals
#check @H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachLo
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachLo
#check @H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachHi
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachHi
#check @H3CompleteOriginalFlexCycleIntervalDec28.exact_prefix_nonempty_symbolic
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.exact_prefix_nonempty_symbolic
#check @H3CompleteOriginalFlexCycleIntervalDec28.exact_wrap_symbolic
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.exact_wrap_symbolic
#check @H3CompleteOriginalFlexCycleIntervalDec28.exact_lower_fold
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.exact_lower_fold
#check @H3CompleteOriginalFlexCycleIntervalDec28.exact_upper_fold
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.exact_upper_fold
#check @H3CompleteOriginalFlexCycleIntervalDec28.actual_arbitrary_original_interval_cycle_iff_single_start_interval
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.actual_arbitrary_original_interval_cycle_iff_single_start_interval
AM_EOF
cat > "$N.lean" <<'N_EOF'
import H3CompleteOriginalFlexCycleIntervalDec28R4

namespace H3CompleteOriginalFlexCycleIntervalDec28

/-- One actual owner at each step, with two partial sums, two translated
    interval endpoints, two common wrap bounds, and one prefix flag. -/
structure Scan where
  sumLo : Int
  sumHi : Int
  clipLo : Int
  clipHi : Int
  commonLo : Int
  commonHi : Int
  good : Bool

abbrev localOK (U lo hi:Nat→Int)(i:Nat):Prop:=
 lo i≤hi i∧constLo lo i≤constHi U hi i∧sum lo (i+1)≤sum hi (i+1)

def initScan (U lo hi:Nat→Int)(n:Nat):Scan:=
 ⟨lo 0,hi 0,0,U 0,max 0 (0-hi 0),min (U (n-1)) (U 0-lo 0),
  decide (lo 0≤hi 0∧0≤U 0∧lo 0≤hi 0)⟩

def nextScan (U lo hi:Nat→Int)(i:Nat)(s:Scan):Scan:=
 let sl:=s.sumLo+lo i
 let sh:=s.sumHi+hi i
 let cl:=max 0 (s.clipLo+lo i)
 let ch:=min (U i) (s.clipHi+hi i)
 ⟨sl,sh,cl,ch,max s.commonLo (cl-sh),min s.commonHi (ch-sl),
   s.good && decide (lo i≤hi i∧cl≤ch∧sl≤sh)⟩

/-- i is the index of the last processed original owner. No search over
    integral transfer magnitudes or over possible starting transfers. -/
def scan (U lo hi:Nat→Int)(n:Nat):Nat→Scan
 | 0=>initScan U lo hi n
 | i+1=>nextScan U lo hi (i+1) (scan U lo hi n i)

theorem scan_values (U lo hi:Nat→Int)(n i:Nat):
 let v:=scan U lo hi n i
 v.sumLo=sum lo (i+1) ∧ v.sumHi=sum hi (i+1) ∧
 v.clipLo=constLo lo i ∧ v.clipHi=constHi U hi i ∧
 v.commonLo=startLowerFold U lo hi n (i+1) ∧
 v.commonHi=startUpperFold U lo hi n (i+1):=by
 induction i with
 | zero=>simp [scan,initScan,sum,constLo,constHi,startLowerFold,startUpperFold]
 | succ i ih=>
   change (scan U lo hi n i).sumLo=sum lo (i+1) ∧
     (scan U lo hi n i).sumHi=sum hi (i+1) ∧
     (scan U lo hi n i).clipLo=constLo lo i ∧
     (scan U lo hi n i).clipHi=constHi U hi i ∧
     (scan U lo hi n i).commonLo=startLowerFold U lo hi n (i+1) ∧
     (scan U lo hi n i).commonHi=startUpperFold U lo hi n (i+1) at ih
   rcases ih with ⟨hsl,hsh,hcl,hch,hl,hh⟩
   simp [scan,nextScan,hsl,hsh,hcl,hch,hl,hh,sum,constLo,constHi,startLowerFold,startUpperFold]

theorem scan_good_iff (U lo hi:Nat→Int)(n i:Nat):
 (scan U lo hi n i).good=true ↔ ∀j,j<i+1→localOK U lo hi j:=by
 induction i with
 | zero=>
   have e:(scan U lo hi n 0).good=true ↔ localOK U lo hi 0:=by
     simp [scan,initScan,localOK,constLo,constHi,sum]
   rw [e]
   constructor
   · intro ok j hj
     have hj0:j=0:=by omega
     simpa [hj0] using ok
   · intro all
     exact all 0 (by omega)
 | succ i ih=>
   have v:=scan_values U lo hi n i
   change (scan U lo hi n i).sumLo=sum lo (i+1) ∧
     (scan U lo hi n i).sumHi=sum hi (i+1) ∧
     (scan U lo hi n i).clipLo=constLo lo i ∧
     (scan U lo hi n i).clipHi=constHi U hi i ∧
     (scan U lo hi n i).commonLo=startLowerFold U lo hi n (i+1) ∧
     (scan U lo hi n i).commonHi=startUpperFold U lo hi n (i+1) at v
   rcases v with ⟨hsl,hsh,hcl,hch,_,_⟩
   have e:(scan U lo hi n (i+1)).good=true ↔
      (scan U lo hi n i).good=true ∧ localOK U lo hi (i+1):=by
     simp [scan,nextScan,hsl,hsh,hcl,hch,localOK,sum,constLo,constHi]
   rw [e,ih]
   constructor
   · intro ok j hj
     by_cases je:j=i+1
     · simpa [je] using ok.2
     · exact ok.1 j (by omega)
   · intro all
     exact ⟨fun j hj=>all j (by omega),all (i+1) (by omega)⟩

/-- The same sealed cyclic transfer test in a single recurrence. For n>0
    it is sound and complete, not a heuristic or a capped starting search. -/
def checkCycle (U lo hi:Nat→Int)(n:Nat):Bool:=
 if n=0 then false else
 let v:=scan U lo hi n (n-1)
 v.good && decide (v.sumLo≤0∧0≤v.sumHi∧
   max v.commonLo v.clipLo≤min v.commonHi v.clipHi)

theorem actual_linear_checker_iff_original_cycle (U lo hi:Nat→Int)(n:Nat)(hn:0<n):
 checkCycle U lo hi n=true ↔ cycle U lo hi n:=by
 rw [actual_arbitrary_original_interval_cycle_iff_single_start_interval U lo hi n hn]
 have hN:n≠0:=by omega
 have hK:n-1+1=n:=by omega
 have v:=scan_values U lo hi n (n-1)
 change (scan U lo hi n (n-1)).sumLo=sum lo (n-1+1) ∧
     (scan U lo hi n (n-1)).sumHi=sum hi (n-1+1) ∧
     (scan U lo hi n (n-1)).clipLo=constLo lo (n-1) ∧
     (scan U lo hi n (n-1)).clipHi=constHi U hi (n-1) ∧
     (scan U lo hi n (n-1)).commonLo=startLowerFold U lo hi n (n-1+1) ∧
     (scan U lo hi n (n-1)).commonHi=startUpperFold U lo hi n (n-1+1) at v
 rcases v with ⟨hsl,hsh,hcl,hch,hl,hh⟩
 simp only [checkCycle,hN,if_false,Bool.and_eq_true_iff,decide_eq_true_iff,
   scan_good_iff,hsl,hsh,hcl,hch,hl,hh,hK,criterion,startLo,startHi]

end H3CompleteOriginalFlexCycleIntervalDec28
N_EOF
cat > "AuditN.lean" <<'AN_EOF'
import H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3
open H3CompleteOriginalFlexCycleIntervalDec28
example (U lo hi:Nat→Int)(n:Nat)(hn:0<n):
 checkCycle U lo hi n=true ↔ cycle U lo hi n :=
 actual_linear_checker_iff_original_cycle U lo hi n hn
example (U lo hi:Nat→Int)(n i:Nat):
 (scan U lo hi n i).good=true ↔ ∀j,j<i+1→localOK U lo hi j :=
 scan_good_iff U lo hi n i
example (U lo hi:Nat→Int)(n i:Nat):
 let v:=scan U lo hi n i
 v.sumLo=sum lo (i+1) ∧ v.sumHi=sum hi (i+1) ∧
 v.clipLo=constLo lo i ∧ v.clipHi=constHi U hi i ∧
 v.commonLo=startLowerFold U lo hi n (i+1) ∧
 v.commonHi=startUpperFold U lo hi n (i+1):=
 scan_values U lo hi n i
#check @H3CompleteOriginalFlexCycleIntervalDec28.scan_values
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.scan_values
#check @H3CompleteOriginalFlexCycleIntervalDec28.scan_good_iff
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.scan_good_iff
#check @H3CompleteOriginalFlexCycleIntervalDec28.actual_linear_checker_iff_original_cycle
#print axioms H3CompleteOriginalFlexCycleIntervalDec28.actual_linear_checker_iff_original_cycle
AN_EOF
printf '%s  %s\n' 0816498a868bbeea6c2f3f8734ff1ade98d0c01ecad42c9d2061a191f7712153 "$M.lean" | sha256sum -c -
printf '%s  %s\n' dc03381362360a8fffaf0304290daa3860ced759c1a35f6b248632059e5092f3 "$N.lean" | sha256sum -c -
printf '%s  %s\n' a7338980947a33f47091fbe295eb7b304a78ce1d03b5fdbd4848ee27ee9b25f1 "AuditM.lean" | sha256sum -c -
printf '%s  %s\n' 590add70b82b5c9dc6ade12f0a9e59f5ef2640f9f71f648d3e8daf1d209e07f1 "AuditN.lean" | sha256sum -c -

T="$M"
AUD="AuditM.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['H3CompleteOriginalFlexCycleIntervalDec28.path_bounds', 'H3CompleteOriginalFlexCycleIntervalDec28.inverse_step_exists', 'H3CompleteOriginalFlexCycleIntervalDec28.path_exists_from_prefix_intervals', 'H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachLo', 'H3CompleteOriginalFlexCycleIntervalDec28.symbolic_reachHi', 'H3CompleteOriginalFlexCycleIntervalDec28.exact_prefix_nonempty_symbolic', 'H3CompleteOriginalFlexCycleIntervalDec28.exact_wrap_symbolic', 'H3CompleteOriginalFlexCycleIntervalDec28.exact_lower_fold', 'H3CompleteOriginalFlexCycleIntervalDec28.exact_upper_fold', 'H3CompleteOriginalFlexCycleIntervalDec28.actual_arbitrary_original_interval_cycle_iff_single_start_interval'])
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
printf '%s\n' 'FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted; exact_all_ten_named_types_and_independent_K; physical_Flex40_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"

T="$N"
AUD="AuditN.lean"
/usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" 2>&1 | tee "$T.strict.log"
/usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" 2>&1 | tee "$T.type-axioms.log"
python3 - "$T" <<'AXIOMS'
import sys,re,json
t=sys.argv[1];s=open(t+'.type-axioms.log').read()
expected=set(['H3CompleteOriginalFlexCycleIntervalDec28.scan_values', 'H3CompleteOriginalFlexCycleIntervalDec28.scan_good_iff', 'H3CompleteOriginalFlexCycleIntervalDec28.actual_linear_checker_iff_original_cycle'])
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
printf '%s\n' 'FBFC_FLEX_SINGLE_STATE_LINEAR_CHECKER_IFF=accepted; exact_three_named_types_and_independent_K; physical_Flex40_consumption_pending; no_cut'|tee "$T.acceptance.log"
files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log)
sha256sum "${files[@]}" > "$T.SHA256SUMS";sha256sum -c "$T.SHA256SUMS"
A=H3-FBFC-Exact-All-Owner-Flex-One-State-Linear-Checker-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS";emit_verified_return "$A" "$A"
