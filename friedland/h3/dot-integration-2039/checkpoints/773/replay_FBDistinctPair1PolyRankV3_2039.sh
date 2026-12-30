#!/bin/bash
# One exact diagnostics-corrected PolyRankV3 module; all six accepted prefixes REUSED.
# Root authorization required. Fail closed at first error, no rank evaluation.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/distinct-pair1-polyrank-v3-source2039
BASE=$R/h3-dot-integration-verified/distinct-pair1-aux-first-2039-v1
AUX=$R/h3-dot-integration-verified/distinct-pair1-aux-v2-2039-v1
FAIL3=$R/h3-dot-integration-verified/distinct-pair1-auxeq-v3-2039-v1
EQ=$R/h3-dot-integration-verified/distinct-pair1-auxeq-v4-2039-v1
FAILPS=$R/h3-dot-integration-verified/distinct-pair1-polysource-v3-2039-v1
POLY=$R/h3-dot-integration-verified/distinct-pair1-polysource-v4-2039-v1
DUAL=$R/h3-dot-integration-verified/distinct-pair1-polydual-rank-2039-v1
PD=$R/h3-dot-integration-verified/distinct-pair1-polydual-resume-2039-v1
FAILRANK=$R/h3-dot-integration-verified/distinct-pair1-polyrank-resume-2039-v1
FB=$R/h3-dot-fb-lead
[[ $# -eq 1 && ! -e "$1" && ${H3_DISTINCT_POLYRANK_V3_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 9fef7113f9622751e8b14b1cf20735effc38e324cda54b875568c8d601b5ce00
(cd "$BASE";sha256sum -c FBV4DistinctPair1Slots2039.ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxCoords2039.FAILED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1Slots2039.status.txt;done)
test "$(sha256sum "$BASE/FBV4DistinctPair1Slots2039.olean"|cut -d' ' -f1)" = 44347d5485557b49a146e2d07a3d1b9c0fe4483993a9f96e5b4f3581bd141a24
test "$(sha256sum "$BASE/FBV4DistinctPair1Slots2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 0cb0845d8a9305c6d49be3da63e0b0aea3a30d42bb683ec722fd0f1b75294c3a
test "$(sha256sum "$BASE/FBV4DistinctPair1AuxCoords2039.FAILED.sha256"|cut -d' ' -f1)" = d15587cb14a45d6ace15b4d4f59c71fea832810cd076c0d3162442421a0f195c
(cd "$AUX";sha256sum -c FBV4DistinctPair1AuxCoordsV2_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxEquationsV2_2039.FAILED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1AuxCoordsV2_2039.status.txt;done)
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxCoordsV2_2039.olean"|cut -d' ' -f1)" = c7b889e22ab9b0538b43ef8424dd9b9998d68a13f661cfae5b4f261f33d18072
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxCoordsV2_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = f35e5d15be0e4a8839e085ab1db24b86d7e4c55d5a9cfeccb1c94878bbfd8099
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxEquationsV2_2039.FAILED.sha256"|cut -d' ' -f1)" = d949b28a6fd2de9eb42124cc902700cd99043affb5b9d055243b23e6eaa73cbd
(cd "$FAIL3";sha256sum -c FBV4DistinctPair1AuxEquationsV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAIL3/FBV4DistinctPair1AuxEquationsV3_2039.FAILED.sha256"|cut -d' ' -f1)" = e4d23e688868b0297b06dc30ee849d6389f0c170b14a9596d04545709d138566
(cd "$EQ";sha256sum -c DISTINCT-AUXEQ-V4-ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxEquationsV4_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1AuxEquationsV4_2039.status.txt;done)
test "$(sha256sum "$EQ/FBV4DistinctPair1AuxEquationsV4_2039.olean"|cut -d' ' -f1)" = 125e3574ebd040c20d5e6347866b8514c2c4a91cc974a508683a6ca5886196d4
test "$(sha256sum "$EQ/FBV4DistinctPair1AuxEquationsV4_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = f56880e38993ea12ca848424e3a830f3cea61fc282697381e73594780373b70f
test "$(sha256sum "$EQ/DISTINCT-AUXEQ-V4-ACCEPTED.sha256"|cut -d' ' -f1)" = c5007ae3372c870e0d4e4c2db3410e47677883486a845bc16862a40c224b84d1
test "$(sha256sum "$POLY/FBV4DistinctPair1PolySourceV4_2039.lean"|cut -d' ' -f1)" = f256d54dacfbb08572f9539dd495e3672b2bc407318e9d3f9850dda332e384cc
test "$(sha256sum "$EQ/FBV4DistinctPair1PolySourceV3_2039.lean"|cut -d' ' -f1)" = e7479f3f7c233e37fb6c7d3d438f20e3b57225cd4da5e727cf7d6e42feec5533
test "$(sha256sum "$POLY/FBV4DistinctPair1PolySourceV4_2039Type.lean"|cut -d' ' -f1)" = 2f3c45bd20476ef57a211116eaef94097ca9e41ceee39d2cb599afc7c66abab3
(cd "$FAILPS";sha256sum -c FBV4DistinctPair1PolySourceV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILPS/FBV4DistinctPair1PolySourceV3_2039.FAILED.sha256"|cut -d' ' -f1)" = e5e13ed4d5683813f7e329b9197b6b96eba07c047d3a3c73e9739e6e0e4d594b
(cd "$POLY";sha256sum -c DISTINCT-POLYSOURCE-V4-ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1PolySourceV4_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1PolySourceV4_2039.status.txt;done)
test "$(sha256sum "$POLY/FBV4DistinctPair1PolySourceV4_2039.olean"|cut -d' ' -f1)" = d0d781d121c3e2f72bf8907631eaeff15526fa166f6db56f9d4ca123149507b2
test "$(sha256sum "$POLY/FBV4DistinctPair1PolySourceV4_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 4b2f266e803574c71865e001defc70fc18ef195157ed12a91e5e2c400c3e7fb3
test "$(sha256sum "$POLY/DISTINCT-POLYSOURCE-V4-ACCEPTED.sha256"|cut -d' ' -f1)" = 2dec3e9c43305e810868ce06b9a787df79181dab1080bc717854b35eda9f6e75
(cd "$DUAL";sha256sum -c DISTINCT-POLYDUAL-RANK-ACCEPTED.sha256 >/dev/null;sha256sum -c FBMarkedDistinctMatrixDuality2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBMarkedDistinctMatrixDuality2039.status.txt;done)
test "$(sha256sum "$DUAL/FBMarkedDistinctMatrixDuality2039.olean"|cut -d' ' -f1)" = f9f42a4a0eccb424fcd2b1f17178b45673f192a51b51114b1ced790d6d32e419
test "$(sha256sum "$DUAL/FBMarkedDistinctMatrixDuality2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 6e146ab131e7f7dbdda25f59f4ef48fb38040730d60e27368783b28ba067f83c
test "$(sha256sum "$DUAL/DISTINCT-POLYDUAL-RANK-ACCEPTED.sha256"|cut -d' ' -f1)" = cbe72eea3c9c0e39c7bcea43e00befe7306c205e6026a38324a5661832f66ca2
(cd "$PD";sha256sum -c DISTINCT-POLYDUAL-V2-ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1PolyDualV2_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1PolyDualV2_2039.status.txt;done)
test "$(sha256sum "$PD/FBV4DistinctPair1PolyDualV2_2039.olean"|cut -d' ' -f1)" = f75688a560b736fae3157ad892b527f3b1a29b6c88d13c3736cbee50ba1e0ef6
test "$(sha256sum "$PD/FBV4DistinctPair1PolyDualV2_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = edf412beca00e5545d1d659a1259067b60439b8260129c8e5473617b4133d005
test "$(sha256sum "$PD/DISTINCT-POLYDUAL-V2-ACCEPTED.sha256"|cut -d' ' -f1)" = 745b447e51ac1c585d86bc54fa3c10928fe51164cde9d41b78ec0262bdd6fd10
test "$(sha256sum "$S/FBV4DistinctPair1PolyRankV3_2039.lean"|cut -d' ' -f1)" = 9408ccfa04b0789a7d16a7764d6e0fd3e09750654eed281bb344614d5c2af7b4
test "$(sha256sum "$DUAL/FBV4DistinctPair1PolyRankV2_2039.lean"|cut -d' ' -f1)" = 415f1cdcadd154c41c47587d9637d8b572bdfeebf1fa052e1ca0646d4a56f4b7
test "$(sha256sum "$S/FBV4DistinctPair1PolyRankV3_2039Type.lean"|cut -d' ' -f1)" = 99422d9b58300c1d2cf221eaadd3010400b6065563ca68f79bc34861b7a7453a
(cd "$FAILRANK";sha256sum -c FBV4DistinctPair1PolyRankV2_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILRANK/FBV4DistinctPair1PolyRankV2_2039.FAILED.sha256"|cut -d' ' -f1)" = 3c33bea3c024431613b5e6d658494c6b7c66f2154ac4ed4faa38aa7e4bfc85a4
test "$(sha256sum "$PD/FBV4DistinctPair1PolyDualV2_2039.lean"|cut -d' ' -f1)" = 6d642e7385219ea3bfa00c1230ed2b24ecdb807e8d504a141af7fb85fd1c0006
test "$(sha256sum "$DUAL/FBV4DistinctPair1PolyDualV2_2039.lean"|cut -d' ' -f1)" = 6d642e7385219ea3bfa00c1230ed2b24ecdb807e8d504a141af7fb85fd1c0006
test "$(sha256sum "$PD/FBV4DistinctPair1PolyDualV2_2039Type.lean"|cut -d' ' -f1)" = 7aebabc287ad70609a6965f2cc654dfd7d9307e899bf708881800485ee0577a3
# Previously actual common polynomial surjectivity, old custody convention.
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.lean"|cut -d' ' -f1)" = 9d2c3265249b678666cbc902bd3c46bf5398e9c92e46850e512979d225f35ea2
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.olean"|cut -d' ' -f1)" = 7f3f2dd48fefd2538aa850a5e843e6c110a1fbde7a12474f4c54e72b6faf5963
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.strict.log"|cut -d' ' -f1)" = 0c41e159e9b541f7c67a5f674d6ad643fbf7bcc24f77ff14c37f6df51b78135d
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.kernel.log"|cut -d' ' -f1)" = 02bb467c125e14168f8f8419e24227eed40b7dfa93775a5425fd89aea87eb30d
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.type.log"|cut -d' ' -f1)" = bf528f9693b30dfed5003ba412addd6d2566cc9a85c7b171fe9081b336a44030
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.strict.stats"|cut -d' ' -f1)" = 70e5a3d132013f7ce3faa9031eb65c757be251c681ac6e0da73572ccd6e7db53
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.kernel.stats"|cut -d' ' -f1)" = ac3672a0f7b0f9ad588d7b17a76812b901e570db676afdc155eda85283554b5d
test "$(sha256sum "$FB/FBCommonPolynomialSurjV3.type.stats"|cut -d' ' -f1)" = 5c5c1d1e88436ea335823a112f00fd1cdf21560d5b346c839e8ad6b5f8e49f41
grep -Fx 'replaying FBCommonPolynomialSurjV3' "$FB/FBCommonPolynomialSurjV3.kernel.log"

MATH=$R/h3-dot-base-recovery/base/old/math-full
test "$(sha256sum "$MATH/Mathlib/Algebra/MvPolynomial/Funext.olean"|cut -d' ' -f1)" = b919fb91ae1e2e360ed3269026e82bbafecf20b3864660813d89ba87eb8e5c11
test "$(sha256sum "$MATH/Mathlib/Data/Complex/Basic.olean"|cut -d' ' -f1)" = 69be9817d4b73030a99d7fbbb29d2ea213ed5a40a838def6594639d24c882462
test "$(sha256sum "$MATH/Mathlib/Tactic/LinearCombination.olean"|cut -d' ' -f1)" = 1d86ffa954ebec9523134d235223fb004c4b7a220ee1f13aac76bedbe986f74f
test "$(sha256sum "$MATH/Mathlib/LinearAlgebra/Matrix/Rank.olean"|cut -d' ' -f1)" = 6b6833d895441cc0df42fd4de48c421b1b61c9d4a7e81da61a0dba289463b248
test "$(sha256sum "$MATH/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.olean"|cut -d' ' -f1)" = 6752c5e411ce2c61ef178d5819a9904ef52819a0f2fdb52a39f1753f16f37481
test "$(sha256sum "$MATH/Mathlib/Algebra/CharZero/Infinite.olean"|cut -d' ' -f1)" = a50f674fd34ddc6aae7642a96792e52789c9e7dae1252abe99857f74528bb540
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBV4DistinctPair1PolyRankV3_2039)
counts=(9)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\nmax_modules=%s\nprevious_slots_replayed=0\nprevious_auxcoords_replayed=0\nprevious_auxequations_replayed=0\nprevious_polysource_replayed=0\nprevious_duality_replayed=0\nprevious_polydual_replayed=0\nphysical_rank_test=none\n' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$PD:$DUAL:$POLY:$EQ:$AUX:$BASE:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for ((j=0;j<limit;j++));do
 n=${mods[$j]};cnt=${counts[$j]}
 set +e
 python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
 strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
 if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
 if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
 if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
 cat "$n.status.txt";tail -15 "$n.strict.log"
 if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
 fi
 grep -Fx "replaying $n" "$n.kernel.log"
 grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
 N="$n" CNT="$cnt" python3 - <<'PY'
import re,os
for suf in ('strict.log','type.log'):
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['CNT']),(suf,len(rows)+none)
 for row in rows:
  names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
  assert not names-{'propext','Classical.choice','Quot.sound'},names
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > DISTINCT-POLYRANK-V3-ACCEPTED.sha256
