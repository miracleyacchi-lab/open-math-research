#!/usr/bin/env bash
# Existing proven external TwoLite40 physical construction, exact original Core.
# Thin width-free arithmetic adapter consumes actual original R5 and packet
# theorem. No geometry reconstruction; later actual TwoLite40.grid hookup.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-broad-actual-native-conditional-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4
G=KernelDischargeActualBroadTwoLiteFromTheExactNativeV24FluxAndRulerDec28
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

cat > "$M.lean" <<'BROAD_EOF'
import H3BroadOriginalTwoLiteActualScalarRoomDec28R4b
import H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4
import FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def ActualBroadOriginalTwoLiteScalarCertificateDec28 (a b t A:ℕ):Prop:=
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let dLo:=2*r/a-b
 let dHi:=(2*r+a-1)/a-b
 let sig:=r*(L a b+c)-a*b*c
 13≤a ∧ 1≤b ∧ b≤2*m ∧ m+1≤b ∧
 (a-1)*(2*b+t+a-4)+4*a<a*(A+1) ∧
 b+(2*m-b)+2≤c ∧ b+(2*m-b)+2≤r ∧
 A≤m*dLo ∧ 0<dLo ∧ 3*dHi+2≤m ∧ 3*dHi+1≤c-b ∧
 r-b-dLo≤(b-(m+1))*(c-b-dHi) ∧
 2*(m+1)+(c-b-dLo-1)*dHi+(sig/a+1)≤r-b-dHi

/-- Literal original V24Flux.fluxBox conclusion. This bridge can be checked
    on the narrow original core arithmetic parent, with no heavy V24 frontend
    import. The native kernel consumer MUST supply the actual fluxBox term,
    the true original balanced bounds and adjacent-ruler equation below. -/
def ActualBroadOriginalFluxBoxConclusionDec28 (a b t A:ℕ):Prop:=
 let c:=L a b+t
 let r:=expected a b c
 let sig:=r*(L a b+c)-a*b*c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 ∃ base:Fin a→ℕ, (∀i,base i≤A) ∧
  ∀i,M i*d i+base (N.symm i)+(r-b-d (N i))=
    (b-M (N (N i)))*(c-b-d (N i))+base i+RectangularH3.EarlyTransport46.balancedOwner100 a sig (N (N i))

theorem actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28
 {a b t A:ℕ}
 (h:ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A)
 (own : ∀i:Fin a, let r:=expected a b (L a b+t);r/a≤RectangularH3.EarlyTransport46.balancedOwner100 a r i∧RectangularH3.EarlyTransport46.balancedOwner100 a r i≤r/a+1)
 (slack : ∀i:Fin a, let c:=L a b+t;let r:=expected a b c;let sig:=r*(L a b+c)-a*b*c;RectangularH3.EarlyTransport46.balancedOwner100 a sig i≤sig/a+1)
 (pairExact : ∀i:Fin a, let r:=expected a b (L a b+t);
   RectangularH3.EarlyTransport46.balancedOwner100 a r i+RectangularH3.EarlyTransport46.balancedOwner100 a r (finRotate a i)=(i.val+2)*r/a-i.val*r/a)
 (flux:ActualBroadOriginalFluxBoxConclusionDec28 a b t A):
 actualTwoLiteCanonicalReadyDec28 a b t=true := by
 unfold ActualBroadOriginalTwoLiteScalarCertificateDec28 at h
 dsimp only at h
 obtain ⟨ha,hb,mlo,mhi,_,_,_,bound,pos,mark,seat,cell,cash⟩:=h
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let dLo:=2*r/a-b
 let dHi:=(2*r+a-1)/a-b
 let sig:=r*(L a b+c)-a*b*c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 let P:=N.symm
 let sg:=RectangularH3.EarlyTransport46.balancedOwner100 a sig
 let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b r
 let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig
 have ap:0<a:=by omega
 have degree (i:Fin a):dLo≤d i∧d i≤dHi:=by
   have pair:2*r/a≤M i+M (N i)∧M i+M (N i)≤(2*r+a-1)/a := by
     change 2*r/a≤RectangularH3.EarlyTransport46.balancedOwner100 a r i+RectangularH3.EarlyTransport46.balancedOwner100 a r (finRotate a i) ∧
       RectangularH3.EarlyTransport46.balancedOwner100 a r i+RectangularH3.EarlyTransport46.balancedOwner100 a r (finRotate a i)≤(2*r+a-1)/a
     have pe:=pairExact i
     change RectangularH3.EarlyTransport46.balancedOwner100 a r i+RectangularH3.EarlyTransport46.balancedOwner100 a r (finRotate a i)=(i.val+2)*r/a-i.val*r/a at pe
     rw [pe,Nat.add_mul]
     exact H3BroadOriginalTwoLiteScalarNoWidthDec28.floor_difference_exact_floor_ceil (x:=i.val*r) (y:=2*r) ap
   change 2*r/a-b≤M i+M (N i)-b∧M i+M (N i)-b≤(2*r+a-1)/a-b
   omega
 have scalar:= H3BroadOriginalTwoLiteScalarNoWidthDec28.real_all_owner_scalar_and_flow_conditions
   (n:=a) (b:=b) (c:=c) (r:=r) (m:=m) (dLo:=dLo) (dHi:=dHi) (A:=A) (S:=sig/a+1)
   M d sg U Z N P own degree slack mlo mhi pos mark seat cell cash bound
   (fun _=>rfl) (fun _=>rfl) flux
 obtain ⟨seats,ml,mh,⟨base,fit,flow⟩,row⟩:=scalar
 have originalSeats:u5OriginalRealTwoPacketSeatsDec26 a b t:=by
   unfold u5OriginalRealTwoPacketSeatsDec26
   dsimp only
   exact seats
 have originalCore:TwoLite40.Core a b t:=by
   unfold TwoLite40.Core
   dsimp only
   refine ⟨ml,mh,⟨fun i=>U i-base i,base,?_,?_⟩,?_⟩
   · intro i
     exact Nat.sub_add_cancel (fit i)
   · intro i
     change U i-base i+base (P i)=Z i
     have stock:U i-base i+base i=U i:=Nat.sub_add_cancel (fit i)
     apply Nat.add_right_cancel (m:=base i)
     calc
       (U i-base i+base (P i))+base i =
           base (P i)+(U i-base i+base i) := by
             rw [Nat.add_comm (U i-base i) (base (P i)),Nat.add_assoc]
       _ = base (P i)+U i := by rw [stock]
       _ = base i+Z i := (flow i).symm
       _ = Z i+base i := Nat.add_comm _ _
   · intro g
     have q:=row g
     unfold TwoLite40.cap38
     exact q
 exact actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28.mpr
    ⟨by omega,hb,originalSeats,originalCore⟩
#print axioms actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28
end
end RectangularH3.Backwards107.YearEnd
BROAD_EOF
cat > "Audit.lean" <<'AUD_EOF'
import ActualBroadOriginalTwoLiteReadyWithLiteralNativeFluxAndRulerProofArgumentsDec28R4
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
example
 {a b t A:ℕ}
 (h:ActualBroadOriginalTwoLiteScalarCertificateDec28 a b t A)
 (own : ∀i:Fin a, let r:=expected a b (L a b+t);r/a≤RectangularH3.EarlyTransport46.balancedOwner100 a r i∧RectangularH3.EarlyTransport46.balancedOwner100 a r i≤r/a+1)
 (slack : ∀i:Fin a, let c:=L a b+t;let r:=expected a b c;let sig:=r*(L a b+c)-a*b*c;RectangularH3.EarlyTransport46.balancedOwner100 a sig i≤sig/a+1)
 (pairExact : ∀i:Fin a, let r:=expected a b (L a b+t);
   RectangularH3.EarlyTransport46.balancedOwner100 a r i+RectangularH3.EarlyTransport46.balancedOwner100 a r (finRotate a i)=(i.val+2)*r/a-i.val*r/a)
 (flux:ActualBroadOriginalFluxBoxConclusionDec28 a b t A):
 actualTwoLiteCanonicalReadyDec28 a b t=true  := actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28 h own slack pairExact flux
#check @actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28
#print axioms actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28
AUD_EOF
cat > "$G.lean" <<'GEN_EOF'

module
import Lean.Replay
open Lean
namespace H3BroadTwoLiteDischargeActualFluxDec28
def stop {α:Type}(s:String):IO α:=throw (IO.userError s)
def nm(s:String):Name:=s.toName
def c(s:String):Expr:=mkConst (nm s)
def ye:="RectangularH3.Backwards107.YearEnd."
def pp:="RectangularH3.EarlyTransport46."
def oldCond:=nm (ye++"actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28")
def fluxName:=nm "RectangularH3.V24Central.fluxBox"
def outputName:=nm (ye++"actual_original_broad_scalar_certificate_implies_canonical_ready_consuming_the_original_V24_fluxBox_no_width_dec28")
def lookup (env:Environment)(n:Name):IO ConstantInfo:=do
  let some ci:=env.toKernelEnv.find? n|stop s!"missing exact previously accepted native declaration {n}"
  pure ci
def appliedType (env:Environment)(n:Name)(args:Array Expr):IO Expr:=do
  let ci←lookup env n
  unless ci.levelParams.isEmpty do stop s!"unexpected mathematical universes {n}"
  let mut t:=ci.type
  for v in args do
    let .forallE _ _ body _:=t.headBeta|stop s!"short original mathematical constant type {n}"
    t:=body.instantiate1 v
  pure t
partial def headZeta (t:Expr):Expr:=
  match t.headBeta with
  |.letE _ _ val body _=>headZeta (body.instantiate1 val)
  |x=>x
def defBody (env:Environment)(t:Expr):IO Expr:=do
  let e:=t.headBeta
  let .const n ls:=e.getAppFn|stop s!"not constant {e}"
  unless ls.isEmpty do stop "original numeric definition unexpectedly polymorphic"
  let ci←lookup env n
  let .defnInfo d:=ci|stop "exact native numeric definition expected"
  pure ((mkAppN d.value e.getAppArgs).headBeta)
def andProj (ty proof:Expr)(right:Bool):IO (Expr×Expr):=do
  let t:=headZeta ty
  unless t.getAppFn.isConstOf (nm "And")&&t.getAppNumArgs==2 do stop s!"actual original scalar conjunction shape {t}"
  let a:=t.getAppArgs[0]!;let b:=t.getAppArgs[1]!
  pure (if right then (b,mkApp3 (c "And.right") a b proof) else (a,mkApp3 (c "And.left") a b proof))
def closedNatLt (a b:Nat):Expr:=
 let at0:=mkNatLit a;let bt0:=mkNatLit b
 let prop:=mkApp2 (c "Nat.lt") at0 bt0
 let inst:=mkApp2 (c "Nat.decLt") at0 bt0
 let rfl:=mkApp2 (mkConst (nm "Eq.refl") [Level.succ Level.zero]) (c "Bool") (c "Bool.true")
 mkApp3 (c "of_decide_eq_true") prop inst rfl
def reflNat (a:Expr):Expr:=mkApp2 (mkConst (nm "Eq.refl") [Level.succ Level.zero]) (c "Nat") a

def actualBoundApplication (env:Environment)(name:Name)(a R ap nz i:Expr):IO (Expr×Expr):=do
  let ci←lookup env name
  unless ci.levelParams.isEmpty do stop "unexpected bound theorem levels"
  let mut t:=ci.type
  let mut f:=mkConst name
  for _ in [:10] do
    let .forallE bn domain body bi:=t.headBeta | return (f,t)
    let v←
      if bn.toString=="a" then pure a
      else if bn.toString=="R" || bn.toString=="r" then pure R
      else if bi.isInstImplicit && domain.getAppFn.isConstOf (nm "NeZero") then pure nz
      else if domain.getAppFn.isConstOf (nm "Fin") then pure i
      else if bn.toString=="ha" || bn.toString=="h" || bn.toString=="ap" then pure ap
      else stop s!"unexpected actual original bound theorem binder {name} {bn} {domain}"
    f:=mkApp f v;t:=body.instantiate1 v
  stop "actual bound theorem binder limit"

def consume (env:Environment):IO (Environment×ConstantInfo):=do
  let ci←lookup env oldCond
  let .forallE a aTy t aBi:=ci.type|stop "certificate a"
  let .forallE b bTy t bBi:=t|stop "certificate b"
  let .forallE n nTy t nBi:=t|stop "certificate t"
  let .forallE cap capTy t capBi:=t|stop "certificate A"
  let .forallE hn hTy _ hBi:=t|stop "certificate input"
  let aV:=mkBVar 4;let bV:=mkBVar 3;let tV:=mkBVar 2;let AV:=mkBVar 1
  -- Extract actual closed-in-binders c,r,m,dLo,dHi,sig from the exact accepted
  -- scalar certificate definition, rather than reconstructing any notation.
  let certExpr:=hTy.liftLooseBVars 0 1
  let mut body←defBody env certExpr
  let mut vals:Array Expr:=#[]
  for _ in [:6] do
    let .letE _ _ value rest _:=body|stop "actual broad certificate six native numeric lets changed"
    vals:=vals.push value;body:=rest.instantiate1 value
  let cV:=vals[0]!;let rV:=vals[1]!;let sig:=vals[5]!
  let mut certFields:Array Expr:=#[]
  let mut ty:=body
  let mut pf:=mkBVar 0
  for _ in [:7] do
    let (_,left)←andProj ty pf false
    let (nextTy,nextPf)←andProj ty pf true
    certFields:=certFields.push left;ty:=nextTy;pf:=nextPf
  let ap:=mkAppN (c "Nat.lt_of_lt_of_le") #[mkNatLit 0,mkNatLit 13,aV,closedNatLt 0 13,certFields[0]!]
  let ne:=mkApp3 (c "Nat.ne_of_gt") aV (mkNatLit 0) ap
  let flax:=#[aV,bV,tV,cV,rV,sig,AV]
  let ft←appliedType env fluxName flax
  let .forallE _ instTy _ _:=ft|stop "actual original V24Flux NeZero binder missing"
  unless instTy.getAppFn.isConstOf (nm "NeZero") do stop "unexpected original V24Flux instance type"
  let nz:=mkAppN (mkConst (nm "NeZero.mk") [Level.zero]) (instTy.getAppArgs.push ne)
  let ownerName:=nm (pp++"balanced_owner_bounds100")
  let pairName:=nm (pp++"balanced_owner_pair_expr100")
  let i:=mkBVar 0
  let finTy:=mkApp (c "Fin") aV
  let (ownerAt,_)←actualBoundApplication env ownerName (aV.liftLooseBVars 0 1) (rV.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let ownerPf:=mkLambda (nm "i") BinderInfo.default finTy ownerAt
  let (sgAt,sgTy)←actualBoundApplication env ownerName (aV.liftLooseBVars 0 1) (sig.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let (_,sgUpper)←andProj sgTy sgAt true
  let sgPf:=mkLambda (nm "i") BinderInfo.default finTy sgUpper
  let (pairAt,_)←actualBoundApplication env pairName (aV.liftLooseBVars 0 1) (rV.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let pairPf:=mkLambda (nm "i") BinderInfo.default finTy pairAt
  -- Original V24Flux.fluxBox has no extra width and exact ordered premises:
  -- ha, hb, c equation, rank equation, slack equation, mlo, mhi, hA, small, enough.
  let fluxArgs:=flax++#[nz,certFields[0]!,certFields[1]!,reflNat cV,reflNat rV,reflNat sig,
    certFields[2]!,certFields[3]!,certFields[4]!,certFields[5]!,certFields[6]!]
  let actualFlux:=mkAppN (mkConst fluxName) fluxArgs
  let args:=#[aV,bV,tV,AV,mkBVar 0,ownerPf,sgPf,pairPf,actualFlux]
  let proof:=mkAppN (mkConst oldCond) args
  let typ←appliedType env oldCond args
  let finalTy:=mkForall a aBi aTy (mkForall b bBi bTy (mkForall n nBi nTy (mkForall cap capBi capTy (mkForall hn hBi hTy typ))))
  let finalPf:=mkLambda a aBi aTy (mkLambda b bBi bTy (mkLambda n nBi nTy (mkLambda cap capBi capTy (mkLambda hn hBi hTy proof))))
  let env2←match env.addDeclCore 0 0 (.thmDecl {name:=outputName,levelParams:=[],type:=finalTy,value:=finalPf}) none (doCheck:=true) with
    |.ok e=>pure e
    |.error ex=>stop (←(ex.toMessageData {}).toString)
  let result←lookup env2 outputName
  IO.println "ACTUAL_ORIGINAL_V24_FLUX_AND_RULER_SUPPLIES_DISCHARGED; broad certificate only; stock doCheck=true; no unproved owner/flux premise retained"
  pure (env2,result)
end H3BroadTwoLiteDischargeActualFluxDec28
GEN_EOF
printf '%s  %s\n' 84f4734e5ca2446b1bf36218a22a661b8e6275a3dc2561812086ef36eaa2ba8d "$M.lean" | sha256sum -c -
printf '%s  %s\n' c91e9a4b8614a875c32c104e31849a75f4de794f0428875dce7802ff911c42ef "Audit.lean" | sha256sum -c -
printf '%s  %s\n' 0571f8c30fc5178f448d4c790bd30e3732ec7285b0da4ddd9d07bae9f01392ab "$G.lean" | sha256sum -c -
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
cat > actual-broad-room-floor-and-ready-checker-pins.json <<'PIN_BROAD'
[
 {"commit":"f9c9b8511f08803e0f38d53245ba9fab4f387f6b","archive":"161696540940-H3-FBFC-Exact-Independent-All-Owner-TwoLite-Scalar-Room-Without-Width-Strict-Type-Independent-K-Dec28R3.tar.xz.b64.txt","bytes":183660,"archive_sha":"5b4b72cc2e21dbaa5c50ec930a90c620647c785b2d38da9cfb8c3418599778ac","module":"H3BroadOriginalTwoLiteActualScalarRoomDec28R4b","raw_sha":"5b9943816351b8c3aca7b3d66e5518bb06afccbff85091c6e8282a87ab3bcfd9","source_sha":"5fb99fc4ee4aded5d90f130c794e3131f703af40d384da65e97198efac76f25c","sums":"H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.SHA256SUMS","accept":"H3BroadOriginalTwoLiteActualScalarRoomDec28R4b.acceptance.log","marker":"FBFC_BROAD_SCALAR_ROOM=accepted;","members":15},
 {"commit":"5a1028ab1c564e8f4888e4bac1444ab39aae6055","archive":"161696540940-H3-FBFC-Exact-Sharp-Adjacent-Degree-Floor-Ceil-Independent-Pure-Strict-Type-Independent-K-Dec28R3.tar.xz.b64.txt","bytes":27856,"archive_sha":"ba7d7a49938f1ef7c9241526a76c26a2c71226d916306043a0a70541c105d8a1","module":"H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4","raw_sha":"2029e79f8e9171c79a29ef7eb0f91b1e2341dc30ad8a3088d9e4c8e73e6ad31a","source_sha":"5d8f0c2c666615ecbdc6a3b2494c81ceab0f03fd7cb198764ba473fc82cb711c","sums":"H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.SHA256SUMS","accept":"H3BroadOriginalTwoLiteSharpDegreeFloorDec28R4.acceptance.log","marker":"FBFC_BROAD_SCALAR_FLOOR_DEGREE=accepted;","members":15},
 {"commit":"41fd24935c129ec39722d115294ff3809abcc7f0","archive":"161645540391-H3-FBFC-Actual-Existing-External-TwoLite40-Complete-Canonical-Flow-Exact-Original-Geometry-Ready-Iff-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt","bytes":163048,"archive_sha":"042e7a8e7eb9661967f35c7acdcc1ba3f2d759ca801421807a7952b79b965cfd","module":"FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28","raw_sha":"2f370bd96e6dcdb7e8571fd0aeb9f17db0e4ada938bcad7e18764a64c02e3311","source_sha":"71334ee323cfada691912162039fd2a32b68169b08c022f102c4d468c1d10883","sums":"SHA256SUMS","accept":"acceptance.log","marker":"CI_FBFC_actual_external_TwoLite40_Core_complete_canonical_flow_and_original_geometry_conditions_iff=accepted;","members":23}
]
PIN_BROAD
python3 - <<'GET_BROAD'|tee actual-broad-room-floor-checker-parent.log
import json,urllib.request,pathlib,hashlib,tarfile,io,base64,re
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('actual-broad-room-floor-and-ready-checker-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit'])
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'+p['archive']
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact K accepted broad scalar/ready checker'}),timeout=60)as r:
  assert r.status==200;s=r.read(350000);assert len(s)<350000
 b=base64.b64decode(b''.join(s.split()),validate=True);assert len(b)==p['bytes'] and H(b)==p['archive_sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  assert t.extractfile(p['accept']).read().decode().startswith(p['marker'])
  n=p['module'];raw=t.extractfile(n+'.olean').read()
  assert H(raw)==p['raw_sha'] and H(t.extractfile(n+'.lean').read())==p['source_sha']
  pathlib.Path(n+'.olean').write_bytes(raw)
  print('ACTUAL_PREVIOUSLY_ACCEPTED_BROAD_OR_READY',n,len(raw),H(raw),len(rows),'no replay',flush=True)
GET_BROAD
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


/usr/bin/time -f 'broad_native_literal_source_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1 |tee strict.log
test -s "$M.olean"
/usr/bin/time -f 'broad_native_literal_exact_type_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 audit-standard-named.py type-axioms.log RectangularH3.Backwards107.YearEnd.actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28
/usr/bin/time -f 'broad_native_literal_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 100 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'CI_FBFC_ACTUAL_BROAD_LITERAL_FLUX_AND_RULER_ARGUMENTS_TO_ORIGINAL_READY=accepted; exact_type; std3; independent_K; conditional_actual_native_flux_and_ruler_discharge_pending; no_cut\n'|tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log actual-accepted-two-lite-core-and-adapter-pin.json exact-accepted-core-and-packet-pins.json accepted-pure-fin-scalar-parents.json actual-broad-room-floor-and-ready-checker-pins.json core-packet-parent.log accepted-TwoLite40-adapter-parent.log actual-broad-room-floor-checker-parent.log fixed-pins.log lean.version runtime-check.log standard-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Broad-Literal-Native-V24Flux-And-Ruler-Conditional-Ready-Strict-Type-Independent-K-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
/usr/bin/time -f 'native_broad_discharge_generator_strict_s=%e peak_rss_kib=%M exit=%x' -o generator.metrics timeout 100 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$G.olean" "$G.lean" 2>&1|tee generator.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' generator.log;then exit 5;fi
printf 'NATIVE_BROAD_LITERAL_FLUX_DISCHARGE_GENERATOR_SOURCE_STRICT_ONLY; no actual proof generated here; pending same actual native kernel environment\n'|tee generator-acceptance.log
gf=("$G.lean" generator.metrics generator.log generator-acceptance.log fixed-pins.log lean.version)
sha256sum "${gf[@]}" > GeneratorSHA256SUMS;sha256sum -c GeneratorSHA256SUMS
A=H3-FBFC-Actual-Broad-Native-V24Flux-Discharge-Generator-Strict-Source-Only-Dec28R2.tar.xz
tar -cJf "$A" -- "${gf[@]}" GeneratorSHA256SUMS;emit_verified_return "$A" "$A"
