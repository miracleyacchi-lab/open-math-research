# Lazy FA a13 source-only exact extraction and bounded runner (2039)

Current read-only dry materialization: generic/source notes+generator+pilot modules total 406,195 uncompressed bytes; ZIP estimate 85,202 bytes (without this runner note), safely below 2 MB. No actual files or Lean written by subagent. Exact generated a13 manifest 5286e37f96fcc211ecdc54df144e71a518fb58f75ef5e5e6a7a5c19567f6080a. Pilot counts 72/70 scalar, 7/2 grouped, 80 direct, 1 color, 661 DP, all frozen metadata only.

## Extraction recipe for authorized parent

Read persistent notes with functions.exec, extract exact blocks (do NOT alter the Lean bodies or generator):
~~~javascript
const [a,b,c]=await Promise.all([
 tools.mcp__dots_memory__read_dream_notes({path:"/agent_notes/H3-FA-LazyPaidAndDispatch2039.md",limit_chars:50000}),
 tools.mcp__dots_memory__read_dream_notes({path:"/agent_notes/H3-FA-LazyCompactDataGenerator2039.md",limit_chars:50000}),
 tools.mcp__dots_memory__read_dream_notes({path:"/agent_notes/H3-FA-LazyPilotExtractionRunner2039.md",limit_chars:50000})
]);
const A=a.structuredContent.text,B=b.structuredContent.text,C=c.structuredContent.text;
const lean=[...A.matchAll(/~~~lean\n([\s\S]*?)~~~\n/g)].map(m=>m[1]);
const py=[...B.matchAll(/~~~python\n([\s\S]*?)~~~\n/g)].map(m=>m[1]);
const sh=[...C.matchAll(/~~~bash\n([\s\S]*?)~~~\n/g)].map(m=>m[1]);
const files={
 "FALazyProducer2039.lean":lean[0],
 "FALazyWidthDispatch2039.lean":lean[1],
 "FALazyProducerDispatchType2039.lean":lean[2],
 "generate_fa_lazy_width_data_v1_2039.py":py[0],
 "generate_fa_lazy_all_widths_v1_2039.py":py[1],
 "verify_fa_lazy_pilot_v1_2039.sh":sh[0],
 "H3-FA-LazyPaidAndDispatch2039.md":A,
 "H3-FA-LazyCompactDataGenerator2039.md":B,
 "H3-FA-LazyPilotExtractionRunner2039.md":C
};
const payload=JSON.stringify(files);
// Parent only: pass payload to its authorized writer as JSON. The following
// shell call creates exclusively new files. If any exist, stop and inspect.
const cmd="cd /workspace/scratch/2ad3bf610b58/h3-dot-fb-lead && python - <<'PY'\nimport json,hashlib\nfrom pathlib import Path\nD=Path('.')\nS=D/'fa-lazy-source-pilot-v1-2039'\nx=json.loads("+JSON.stringify(payload)+")\nH=lambda b:hashlib.sha256(b).hexdigest()\npins={'FALazyProducer2039.lean':'c76e96f23040a8fed928c2835cf954f7b674bbffec6944950759548072c5b093','FALazyWidthDispatch2039.lean':'7bd7a2600ce3cf2ffd0620b4865f4badf4613d8b45b957c11c477bdbd2a18bb7','FALazyProducerDispatchType2039.lean':'027961d9740cf798f031c915c0496b994c52cadbc31e7ea1001f2e76a020ece0','generate_fa_lazy_width_data_v1_2039.py':'79ef833c5c58b14e0b10f6c8f122ef7aa2d35b80addf7303a88f2be97921b11e','generate_fa_lazy_all_widths_v1_2039.py':'bc0795b3ce178f3961b8956fe9b5bb76f5676b11a217398f5974aa88baebd94e'}\nassert not S.exists() and not (D/'fa-lazy-data-a13-v1-2039').exists()\nfor n,h in pins.items():assert H(x[n].encode())==h,(n,h)\nfor n in x:\n if n.endswith('.py'):assert not (D/n).exists(),n\nS.mkdir()\nfor n,s in x.items():\n p=(D if n.endswith('.py') else S)/n\n with p.open('xb') as f:f.write(s.encode())\n print(p,H(p.read_bytes()))\nPY";
text(await tools.exec_command({cmd}))
~~~

Only after source extraction succeeds, generate pilot (no Lean):
    cd /workspace/scratch/2ad3bf610b58/h3-dot-fb-lead
    python generate_fa_lazy_width_data_v1_2039.py --a 13 --source-only
    sha256sum fa-lazy-data-a13-v1-2039/manifest.json
Expected manifest SHA 5286e37f96fcc211ecdc54df144e71a518fb58f75ef5e5e6a7a5c19567f6080a. It is exact metadata, not proof. Package only the two generator scripts from this directory, isolated fa-lazy-source-pilot-v1-2039 directory, and isolated fa-lazy-data-a13-v1-2039 directory (currently source/type manifests only). Exclude all .olean/logs and original source JSON files; source bundle is ~0.1MB compressed. Preserve originals and check total ZIP ≤2MB. 

## Full minimal verification runner (source only)
This is a separate runner source, not run. It uses exact selected actual provider chain without importing old broad geometry archives or QR local bank. All 36 manifests, all contents were read-only checked SHA OK. Generic source SHA pinned below. Verify generic Producer, Dispatch, and separate combined type before data declarations. Each family in separate bounded strict/K/type/K slot. No all_valid or whole-width proof in this runner.

~~~bash
#!/usr/bin/env bash
set -euo pipefail
[ "${H3_FA_LAZY_APPROVED:-}" = 1 ] && [ "$#" -eq 1 ] || { echo 'Explicit one module approval required';exit 20; }
S=$(cd "$(dirname "$0")";pwd); W=$(dirname "$S"); R=$(dirname "$W")
I="$R/h3-dot-integration-verified"; V="$R/h3-dot-base-recovery/base/v"; P="$W/fa-lazy-data-a13-v1-2039"
M="$1"
case "$M" in
 FALazyProducer2039|FALazyWidthDispatch2039|FALazyProducerDispatchType2039) D="$S";;
 FALazyData1451A13V1_2039|FALazyData869A13V1_2039|FALazyData329A13V1_2039|FALazyData41A13V1_2039|FALazyData809A13V1_2039|FALazyData6A13V1_2039|FALazyDPDataA13V1_2039|FALazyDataA13V1_2039) D="$P";;
 *) echo 'Target not in exact authorized pilot list';exit 20;;
esac
(cd "$S";sha256sum -c - <<'SRC'
c76e96f23040a8fed928c2835cf954f7b674bbffec6944950759548072c5b093  FALazyProducer2039.lean
7bd7a2600ce3cf2ffd0620b4865f4badf4613d8b45b957c11c477bdbd2a18bb7  FALazyWidthDispatch2039.lean
027961d9740cf798f031c915c0496b994c52cadbc31e7ea1001f2e76a020ece0  FALazyProducerDispatchType2039.lean
SRC
)
prefix=""
while IFS='|' read -r dir man pin;do
 d="$I/$dir"
 (cd "$d";printf '%s  %s\n' "$pin" "$man"|sha256sum -c - >/dev/null;sha256sum -c "$man" >/dev/null)
 prefix="$prefix:$d"
done <<'PROVIDERS'
selected-finite-core-2039-v1|SELECTED-ACTUAL-FINITE-CORE.sha256|314c11250df77e3f88e5927dafd14476d3d3b19fea0e54575822f277c1956e35
selected-DP29-stage-A2039-v1|DP-STAGE-A-ACCEPTED.sha256|cfaa75ee8c8bb998f1a3e81ef06d5b544524b26d68ea1f7f9875b02d73ffeb34
selected-DP29-stage-B2039-v1|DP-STAGE-B-ACCEPTED.sha256|dd3ea3689c1fea9cb97690b9574eb75fea42174e45e800ad1c37c62cf723c9ed
selected-DP29-stage-C2039-v1|DP-STAGE-C-ACCEPTED.sha256|5ab66a30d0908310ba01bfd8f1c546926fa0c0f9fd32c3b08986aa07dbb1b7d3
fa1335-rate-support57-2039-v1|FA1335-SUPPORT57-ACCEPTED.sha256|1d2b632d9d579a1c5b3fc4e86efb6c03542442161132f11957d2bd68966c3501
fa1335-generic-packet-core-2039-v1|FA1335-GENERIC-PACKET-ACCEPTED-v2.sha256|497b1dff7dec3c55bd4aeec676fd4aeb813ad8fe202a38fe307ea8b976fb800c
fa1335-generic-geometry-A-2039-v1|FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256|a48722802d3e83c9ee5dd610e73ef9f0e92a398b513a4e92af742f2c250ae230
fa1335-generic-geometry-B-2039-v1|FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256|5ce1da271091abb6be7fd3d77fb593a53af65bb8b921bfa2c73f647af94a6978
fa1335-generic-geometry-C-2039-v1|FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256|dc25353ef4719c42a9ff1754fbb1852a1dbca7ee8202a59d5d83a9a3a9dfd4a5
fa-uniform-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|77aad2b4b991e0b502ea67c08aaed6a6dd40d6e779158765d28547f872472954
fa-uniform-selected-stage002-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|03d418b6fb350d642a3a38aaae7e855d3b2a52cd20cc3ebd7c0bc0a323680205
fa-uniform-selected-stage003-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|e8f7874ee94209192e1fe8f743aa043f0b693b7dae770cdfac3ca6184a219606
fa-uniform-selected-stage004-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|42d751aa95741588f627e5fc68d2c21ae96f57f050181874bdef5e19d1c85cdf
fa-uniform-selected-stage005-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|96bd75017b150aad31f7288b7c509b70de777b2568e89733ddc163eb5bb2223b
fa-direct-delta-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|18544836c7c7d6bf28cab38ce5b3758475b9ee2155629b6333ea33c44210a879
fa-fast-aggregate-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|d7ee366ab6fdb521beda5b4af6a8d10fd5ef7a46393d221b0d0ab828f9154d07
fa-color-delta-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|9af9e9a37992f9d9b7592a4072fb509de8efb996828ebbef59a67d55696c0a16
fa-direct-fast-delta-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|e417cbae7e6bc43cc26962b78492a10a1920d97d456e98730ad732f68186b8b9
finite-postDP-enumeration-2039-v1|FINITE-RANK-ENUMERATION-ACCEPTED.sha256|26fb178350334793c3326d969d93e71b74b554df5dad60c33916306dc1be9c4f
finite-postDP-enumeration-2039-v3|FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256|80640e25e7a438ec587c6deb78c039d4b684c60874d5f6eee85da0dc5ce731c0
finite-dispatch-2039-v1|FINITE-DISPATCH-ACCEPTED.sha256|7369afbd16b11bcc0a486876ba9e831ccc5affdec73306adee35d60830855098
selected-DP29-symbolic-2039-v1|DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256|f75e3d3634f235672f3ecbe6a273542495b5b4fcf2324216baff8a9f8f81c210
finite-postDP-executable-core-2039-v1|FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256|dd4a69335693af978c260d4c811abb31e164d9d525d9bb2c303e9cd397bfbbe2
finite-postDP-executable-core-2039-v3|FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256|0d0d426ad66b663d982a7cb7783447a2d1a2ac9d2113cb2901f90c48842f1638
finite-postDP-width-grid-2039-v1|FINITE-POST-DP-WIDTH-ACCEPTED.sha256|de5f8756f2f1efc183cb26025b071f5dee5c5aaba85a67df87243acdd92cb644
finite-postDP-grid-paid-or-2039-v1|GRID-PAID-OR-ACCEPTED.sha256|b0c07df26b41605f37e489bb058fe2fd3054519090ac35972906f1e1dc2d0664
finite-postDP-generic-producer-adapter-2039-v1|GENERIC-PRODUCER-ADAPTER-ACCEPTED.sha256|38eca2f539b6838083063d816fd7670ef262350a9787dd183bde001fb97ab188
finite-postDP-rank-band-proof-2039-v1|RANK-BAND-PROOF-ACCEPTED.sha256|61079e4b5ccfbfd76f89ddb4bc9efb8c5ef29a264c5ddde42d8c13aa18c48797
fa-13x21-one-width-predecessors-2039-v1|ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256|7cd4ad8260904c49e1c714995eaa95b0ed7b31f0bcc8a58d170e2d5735b5315e
former-old-prefix-2039-v1|FORMER-OLD-PREFIX-ACCEPTED.sha256|34339537fea2b7f782ddec3cc9df730d5a0867dd3253af0b5ecfb322a2de7f76
former-hard-2039-v1|FORMER-HARD-ACCEPTED.sha256|1205717d3fb32cbf8a5cd85d2d88f83dd21fcf0c34e22ae2d48817cec2df0e2e
former-flow-2039-v1|FORMER-FLOW-ACCEPTED.sha256|3775c09162ea62f4bc986dc89be605dfa226e4788d16b7f6be67c1f94cb12a60
former-old-or-2039-v1|FORMER-OLD-OR-ACCEPTED.sha256|d1652dd31990eb7de94dc6d68f0945e669bab4188452e307a515d109b766d812
former-old-scope-2039-v1|FORMER-OLD-SCOPE-ACCEPTED.sha256|57f38628004ff09601c0a2a4ec321cdfb03c825f3913d5fe4a92d1616cf6ec06
finite-postDP-old-keep-done1161-2039-v1|FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256|8d99e7a8c41df8908a842b0632043b86e8cc94235f8606c096598efab5746bfa
former-width-metadata-2039-v2|FORMER-WIDTH-METADATA-ACCEPTED.sha256|f9b8325e8101601e7772c221a46972f0e0984c8090f317ae86c44b2481e515cc
PROVIDERS
prefix="${prefix#:}"
prior(){ (cd "$1";sha256sum -c "$2.checksums" >/dev/null;grep -Fx exit=0 "$2.strict.exit";grep -Fx exit=0 "$2.kernel.exit"); }
if [[ "$M" == FALazyProducerDispatchType2039 || "$D" == "$P" ]];then
 prior "$S" FALazyProducer2039
 prior "$S" FALazyWidthDispatch2039
fi
if [[ "$D" == "$P" ]];then
 prior "$S" FALazyProducerDispatchType2039
 (cd "$P";printf '%s  manifest.json\n' 5286e37f96fcc211ecdc54df144e71a518fb58f75ef5e5e6a7a5c19567f6080a|sha256sum -c -)
 python - "$P" <<'PYCHECK'
from pathlib import Path
import json,sys,hashlib
p=Path(sys.argv[1]);j=json.loads((p/'manifest.json').read_text())
assert j['a']==13
for n,h in j['outputs'].items():assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
PYCHECK
 if [[ "$M" == FALazyDataA13V1_2039 ]];then
  for n in FALazyData1451A13V1_2039 FALazyData869A13V1_2039 FALazyData329A13V1_2039 FALazyData41A13V1_2039 FALazyData809A13V1_2039 FALazyData6A13V1_2039 FALazyDPDataA13V1_2039;do prior "$P" "$n";prior "$P" "${n}Type";done
 fi
 todo=("$M" "${M}Type")
else todo=("$M");fi
gate(){ awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo;test "$(df -Pk "$W"|awk 'NR==2{print $4}')" -ge 1677722; }
audit(){ python - "$1" "$2" <<'PYAXIOMS'
from pathlib import Path
import re,sys
s,l=map(lambda p:Path(p).read_text(),sys.argv[1:])
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',l)
m=list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",l,re.S))
assert len(m)==len(re.findall(r'^\s*#print axioms\s+',s,re.M)) and len(m)>0
for x in m:
 if x.group(1):assert {a.strip() for a in x.group(1).split(',')}<={'propext','Classical.choice','Quot.sound'}
PYAXIOMS
}
exec 9>"$R/h3-dot-lean.lock";flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
gate || exit 2
cd "$V";source env65.sh
export LEAN_PATH="$S:$P:$prefix:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$D";ulimit -s 262144
start=$SECONDS
for T in "${todo[@]}";do
 gate || exit 2
 [[ ! -e "$T.strict.log" && ! -e "$T.kernel.log" && ! -e "$T.olean" ]] || { echo 'old attempt or object exists; no identical replay';exit 22; }
 remain=$((130-(SECONDS-start)));((remain>=10)) || exit 24
 ((remain>90)) && remain=90
 set +e
 timeout "${remain}s" python "$ROOT65/time65.py" "$T.strict.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" >"$T.strict.log" 2>&1
 a=$?;set -e;echo "exit=$a" >"$T.strict.exit";cat "$T.strict.log";[[ "$a" == 0 ]] || exit "$a"
 audit "$T.lean" "$T.strict.log";gate || exit 2
 remain=$((130-(SECONDS-start)));((remain>=10)) || exit 24
 ((remain>90)) && remain=90
 set +e
 timeout "${remain}s" python "$ROOT65/time65.py" "$T.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$T" >"$T.kernel.log" 2>&1
 b=$?;set -e;echo "exit=$b" >"$T.kernel.exit";cat "$T.kernel.log";[[ "$b" == 0 ]] || exit "$b"
 grep -Fx "replaying $T" "$T.kernel.log"
 sha256sum "$T".{lean,olean,strict.stats,strict.log,strict.exit,K.stats,kernel.log,kernel.exit} >"$T.checksums"
done
echo "ACTUAL strict/K/std3 checked $M (generic awaits combined Type; data includes Type)"
~~~

Proof order (each with explicit parent lock approval): FALazyProducer2039, FALazyWidthDispatch2039, FALazyProducerDispatchType2039. Source-only data modules may already be generated but do not verify them until exact generic combined type/K PASS. Example command: H3_FA_LAZY_APPROVED=1 bash fa-lazy-source-pilot-v1-2039/verify_fa_lazy_pilot_v1_2039.sh FALazyProducer2039 . A missing dependency or local Lean syntax error requires a changed immutable source, never an identical retry. 
