#!/usr/bin/env bash
set -euo pipefail
[ "${H3_FA_OLD_GUIDE_APPROVED:-}" = 1 ] && [ "$#" -eq 1 ] || { echo 'explicit single module approval required';exit 20; }
S=$(cd "$(dirname "$0")";pwd);R=$(cd "$S/../..";pwd);I="$R/h3-dot-integration-verified";V="$R/h3-dot-base-recovery/base/v";C="$R/h3-dot-integration-candidates";M="$1"
case "$M" in
 FAOldGuideV1_2039|FAOldGuideV1_2039Type|FAOldGuideW13_39V1_2039|FAOldGuideW13_39V1_2039Type) MODE=pilot;;
 FAOldGuideW14_43V1_2039|FAOldGuideW15_45V1_2039|FAOldGuideW17_54V1_2039|FAOldGuideW18_53V1_2039|FAOldGuideW18_57V1_2039|FAOldGuideW18_58V1_2039|FAOldGuideW18_59V1_2039|FAOldGuideW18_60V1_2039|FAOldGuideW19_55V1_2039|FAOldGuideW20_59V1_2039|FAOldGuideW20_61V1_2039|FAOldGuideW20_63V1_2039|FAOldGuideW21_61V1_2039|FAOldGuideW24_49V1_2039|FAOldGuideW14_43V1_2039Type|FAOldGuideW15_45V1_2039Type|FAOldGuideW17_54V1_2039Type|FAOldGuideW18_53V1_2039Type|FAOldGuideW18_57V1_2039Type|FAOldGuideW18_58V1_2039Type|FAOldGuideW18_59V1_2039Type|FAOldGuideW18_60V1_2039Type|FAOldGuideW19_55V1_2039Type|FAOldGuideW20_59V1_2039Type|FAOldGuideW20_61V1_2039Type|FAOldGuideW20_63V1_2039Type|FAOldGuideW21_61V1_2039Type|FAOldGuideW24_49V1_2039Type) MODE=remaining;;
 *) echo 'not a frozen source module';exit 20;;
esac
check(){ printf '%s  %s\n' "$2" "$1"|sha256sum -c - >/dev/null; }
check "$S/generate_fa_old_guide_widths2039.py" 2e25bf432f6b89f2c4a8bc4b1da687daf5c86d2cdebaff5ab9286b3eb2339624
check "$S/FAOldGuideV1_2039.lean" d47cc876a47f56b052b8cb023c0737a13884660a8eddf78f191fe088bb9da30a
check "$S/FAOldGuideV1_2039Type.lean" 6f5f0665121c7d814eb4f6aaf45dc3869b64fa3321cf5f337303124703813607
check "$C/run_monitored.py" 30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66
check "$V/env65.sh" 718e7f3599a70e7e607a3cd5a37194b5438afffccf541373fbb3854a3340be64
if [[ "$M" != FAOldGuideV1_2039* ]];then
  if [[ "$MODE" == pilot ]];then pin=2059656a2bca417fd7838d3dc85a1b01ffabaf88a83e813464cb416ccb570b80
  else pin=2059642c84bb9af82969633e187f71c882f83792c4d2c4609fd9387770cceb09;fi
  data="$S/OLD-GUIDE-DATA-MANIFEST-$MODE.json";check "$data" "$pin"
  python - "$S" "$data" "$M" <<'PYDATA'
from pathlib import Path
import sys,json,hashlib
s=Path(sys.argv[1]);d=json.loads(Path(sys.argv[2]).read_text());m=sys.argv[3]+'.lean'
assert m in d['outputs']
for n,h in d['outputs'].items():assert hashlib.sha256((s/n).read_bytes()).hexdigest()==h
PYDATA
fi
prefix=""
while IFS='|' read -r d man hash;do
  p="$I/$d";check "$p/$man" "$hash";(cd "$p";sha256sum -c "$man" >/dev/null)
  prefix="$prefix:$p"
done <<'PROVIDERS'
selected-finite-core-2039-v1|SELECTED-ACTUAL-FINITE-CORE.sha256|314c11250df77e3f88e5927dafd14476d3d3b19fea0e54575822f277c1956e35
selected-DP29-stage-A2039-v1|DP-STAGE-A-ACCEPTED.sha256|cfaa75ee8c8bb998f1a3e81ef06d5b544524b26d68ea1f7f9875b02d73ffeb34
selected-DP29-stage-B2039-v1|DP-STAGE-B-ACCEPTED.sha256|dd3ea3689c1fea9cb97690b9574eb75fea42174e45e800ad1c37c62cf723c9ed
selected-DP29-stage-C2039-v1|DP-STAGE-C-ACCEPTED.sha256|5ab66a30d0908310ba01bfd8f1c546926fa0c0f9fd32c3b08986aa07dbb1b7d3
finite-postDP-enumeration-2039-v1|FINITE-RANK-ENUMERATION-ACCEPTED.sha256|26fb178350334793c3326d969d93e71b74b554df5dad60c33916306dc1be9c4f
finite-postDP-enumeration-2039-v3|FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256|80640e25e7a438ec587c6deb78c039d4b684c60874d5f6eee85da0dc5ce731c0
finite-dispatch-2039-v1|FINITE-DISPATCH-ACCEPTED.sha256|7369afbd16b11bcc0a486876ba9e831ccc5affdec73306adee35d60830855098
selected-DP29-symbolic-2039-v1|DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256|f75e3d3634f235672f3ecbe6a273542495b5b4fcf2324216baff8a9f8f81c210
finite-postDP-executable-core-2039-v1|FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256|dd4a69335693af978c260d4c811abb31e164d9d525d9bb2c303e9cd397bfbbe2
finite-postDP-executable-core-2039-v3|FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256|0d0d426ad66b663d982a7cb7783447a2d1a2ac9d2113cb2901f90c48842f1638
finite-postDP-width-grid-2039-v1|FINITE-POST-DP-WIDTH-ACCEPTED.sha256|de5f8756f2f1efc183cb26025b071f5dee5c5aaba85a67df87243acdd92cb644
finite-postDP-rank-band-proof-2039-v1|RANK-BAND-PROOF-ACCEPTED.sha256|61079e4b5ccfbfd76f89ddb4bc9efb8c5ef29a264c5ddde42d8c13aa18c48797
fa-13x21-one-width-predecessors-2039-v1|ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256|7cd4ad8260904c49e1c714995eaa95b0ed7b31f0bcc8a58d170e2d5735b5315e
former-hard-2039-v1|FORMER-HARD-ACCEPTED.sha256|1205717d3fb32cbf8a5cd85d2d88f83dd21fcf0c34e22ae2d48817cec2df0e2e
former-flow-2039-v1|FORMER-FLOW-ACCEPTED.sha256|3775c09162ea62f4bc986dc89be605dfa226e4788d16b7f6be67c1f94cb12a60
former-old-scope-2039-v1|FORMER-OLD-SCOPE-ACCEPTED.sha256|57f38628004ff09601c0a2a4ec321cdfb03c825f3913d5fe4a92d1616cf6ec06
finite-postDP-old-keep-done1161-2039-v1|FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256|8d99e7a8c41df8908a842b0632043b86e8cc94235f8606c096598efab5746bfa
former-width-metadata-2039-v2|FORMER-WIDTH-METADATA-ACCEPTED.sha256|f9b8325e8101601e7772c221a46972f0e0984c8090f317ae86c44b2481e515cc
former-checked-small-2039-v1|FORMER-CHECKED-SMALL-ACCEPTED.sha256|5d1198d7ca9eeb07343e1f0c2225e68aba3d147ace3b1343f4a4f341957651e4
former-checked-proj-2039-v1|FORMER-CHECKED-PROJ-ACCEPTED.sha256|27909bf4879c2fcb63d4019dc6d39ca2c8094c9efed5f34ceaef741de8ad50a7
former-bank-2039-v1|FORMER-BANK-ACCEPTED.sha256|5870fbf9bd10aab7bbc1186169494b2205473a7e2ca975f0c58c574ee5b5244f
former-ridge-scan-2039-v2|FORMER-RIDGE-V2-ACCEPTED.sha256|b4efdb4fe060608ca9941fadf57f402ddead116b391eee460dc0d6f744be4ab2
finite-postDP-scanV-eq-2039-v1|FINITE-POST-DP-EQ-ACCEPTED.sha256|218b53264a89ccdcdf3cb723268da36127d6c87277ce40c0b2a3ce734f7aeb9f
fa1321-fc985-supplied-eight-2039-v1|FORMER-FC985-SUPPLIED-13X21-ACCEPTED.sha256|1a916faf3e522abc37311ea0a56f748f4d6aecb432a65ef351d5aa32c4308c3d
PROVIDERS
F="$I/selected-finite-core-2039-v1"
check "$F/FAGuard2039.SHA256SUMS" 2a001654e2f791d883aa7b7479c97a6d866466611b5756274a0eb2cb6a090ba9
check "$F/FinitePortNarrow2039.SHA256SUMS" 3653708b3a95c5ec3e044580a25f5f3542209e226e0496adbbab8cea82e19678
(cd "$F";sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null)
R1="$I/former-ridge-scan-2039-v1";check "$R1/FBFormerRidgeScanNumeric2039.olean" 8a7f049b6f4d9dce4132e82788efba94c02673efefc2395c5623108dfaef6371
grep -Fx strict_exit=0 "$R1/FBFormerRidgeScanNumeric2039.status.txt";grep -Fx K_exit=0 "$R1/FBFormerRidgeScanNumeric2039.status.txt"
prefix="${prefix#:}:$R1"
prior(){ (cd "$S";sha256sum -c "$1.checksums" >/dev/null;grep -Fx exit=0 "$1.strict.exit";grep -Fx exit=0 "$1.kernel.exit"); }
if [[ "$M" == *Type ]];then prior "${M%Type}";fi
if [[ "$M" != FAOldGuideV1_2039* ]];then prior FAOldGuideV1_2039;prior FAOldGuideV1_2039Type;fi
if [[ "$MODE" == remaining ]];then prior FAOldGuideW13_39V1_2039;prior FAOldGuideW13_39V1_2039Type;fi
gate(){ awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo && test "$(df -Pk "$S"|awk 'NR==2{print $4}')" -ge 1677722; }
audit(){ python - "$1" "$2" <<'PYAUDIT'
from pathlib import Path
import re,sys
s,l=map(lambda p:Path(p).read_text(),sys.argv[1:])
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',l)
m=list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",l,re.S))
assert len(m)==len(re.findall(r'^\s*#print axioms\s+',s,re.M)) and len(m)>0
for x in m:
 if x.group(1):assert {a.strip() for a in x.group(1).split(',')}<={'propext','Classical.choice','Quot.sound'}
PYAUDIT
}
exec 9>"$R/h3-dot-lean.lock";flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
gate || exit 2
cd "$V";source env65.sh
export LEAN_PATH="$S:$prefix:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$S";ulimit -s 262144
[[ ! -e "$M.olean" && ! -e "$M.strict.log" && ! -e "$M.kernel.log" ]] || { echo 'immutable attempt exists, no replay';exit 22; }
start=$SECONDS
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
set +e
python "$C/run_monitored.py" 90 lean "${opts[@]}" -o "$M.olean" "$M.lean" >"$M.strict.log" 2>&1;a=$?
set -e;printf 'exit=%s\n' "$a" >"$M.strict.exit";cat "$M.strict.log";[[ "$a" == 0 ]] || exit "$a"
audit "$M.lean" "$M.strict.log";gate || exit 2
remaining=$((150-(SECONDS-start)));((remaining>=10)) || exit 24
((remaining>100)) && remaining=100
set +e
python "$C/run_monitored.py" "$remaining" leanchecker -v "$M" >"$M.kernel.log" 2>&1;b=$?
set -e;printf 'exit=%s\n' "$b" >"$M.kernel.exit";cat "$M.kernel.log";[[ "$b" == 0 ]] || exit "$b"
grep -Fx "replaying $M" "$M.kernel.log"
sha256sum "$M".{lean,olean,strict.log,strict.exit,kernel.log,kernel.exit} >"$M.checksums"
echo "Actual strict and independent kernel PASS $M; exact Type imported separately."
