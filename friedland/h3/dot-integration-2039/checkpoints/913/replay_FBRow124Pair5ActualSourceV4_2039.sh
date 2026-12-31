#!/bin/bash
# ActualSourceV4: eliminate opaque embedding coercion by three exact physical source-color changes, no other proof change.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/row124-pair5-foundations-source2039
NEW=$P/row124-pair5-partitions-v3-source2039
FAILPART=$R/h3-dot-integration-verified/row124-pair5-partitions-v2-2039-v1
PART=$R/h3-dot-integration-verified/row124-pair5-partitions-v3-2039-v1
VARSRC=$P/row124-pair5-variable-v3-source2039
FAILVAR=$R/h3-dot-integration-verified/row124-pair5-variable-v2-2039-v1
VARV4=$P/row124-pair5-variable-v4-source2039
FAILVAR3=$R/h3-dot-integration-verified/row124-pair5-variable-v3-2039-v1
VARV5=$P/row124-pair5-variable-v5-source2039
FAILVAR4=$R/h3-dot-integration-verified/row124-pair5-variable-v4-2039-v1
VAR=$R/h3-dot-integration-verified/row124-pair5-variable-v5-2039-v1
DSSRC=$P/row124-pair5-directsum-v3-source2039
FAILDS=$R/h3-dot-integration-verified/row124-pair5-directsum-v2-2039-v1
DS=$R/h3-dot-integration-verified/row124-pair5-directsum-v3-2039-v1
LITSRC=$P/row124-pair5-literalsolve-v2-source2039
LIT=$R/h3-dot-integration-verified/row124-pair5-literalsolve-v2-2039-v1
PHYS=$P/row124-pair5-actualsource-v2-source2039
PHYS3=$P/row124-pair5-actualsource-v3-source2039
FAILPHYS=$R/h3-dot-integration-verified/row124-pair5-actualsource-v2-2039-v1
PHYS4=$P/row124-pair5-actualsource-v4-source2039
FAILPHYS3=$R/h3-dot-integration-verified/row124-pair5-actualsource-v3-2039-v1
MATH=$R/h3-dot-base-recovery/base/old/math-full
FB=$R/h3-dot-fb-lead
[[ $# -eq 1 && ! -e "$1" && ${H3_ROW124_PAIR5_ACTUALSOURCE_V4_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 3813614eb9a2948af01073b73ce1f806537eaf5b3a967484ac3360cc2c8f37f0
test "$(sha256sum "$S/ORIGINAL-SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 9f7785a0ac3506b4bad06c4a39c78319a671d2b5cbd9d3d65cf9a261b96e5fcd
(cd "$FB";sha256sum -c "$S/ORIGINAL-SOURCE-MANIFEST.sha256" >/dev/null)
test "$(sha256sum "$S/FBMarkedSingletonPartitionsV2_2039.lean"|cut -d' ' -f1)" = ac175b87128430491e4b44ea4b78ef9e354ec656de51055c5382affa90c336c1
test "$(sha256sum "$S/FBMarkedSingletonPartitionsV2_2039Type.lean"|cut -d' ' -f1)" = 87d3253e290535dee130056de77fd47c80ef72287bdbe917338ad5289acab065
(cd "$FAILPART";sha256sum -c FBMarkedSingletonPartitionsV2_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILPART/FBMarkedSingletonPartitionsV2_2039.FAILED.sha256"|cut -d' ' -f1)" = b9b7b117289e82882967cfa4f4f4d25ebb04c3aadc3dc4501534ca5b686a9ee6
grep -Fx 'strict_exit=1' "$FAILPART/FBMarkedSingletonPartitionsV2_2039.status.txt"
test "$(sha256sum "$MATH/Mathlib/Algebra/BigOperators/Group/Finset/Basic.olean"|cut -d' ' -f1)" = 5b6daf8fb8a469491a156cf9cee931c7f13411a4b9193bf4dc2d40d23d79f615
(cd "$NEW";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$NEW/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = ed1c0256805f40d77edb15b7c52940721e4d258aa865231ab9db0e9f21e5d1cf
test "$(sha256sum "$NEW/FBMarkedSingletonPartitionsV3_2039.lean"|cut -d' ' -f1)" = 5136ca8fec41d8cc605817764c5bfc1c8b84bf45b200672e1af8ac847a8fca11
test "$(sha256sum "$NEW/FBMarkedSingletonPartitionsV3_2039Type.lean"|cut -d' ' -f1)" = 8bfa3b7aaf5dadd11c4c290f86b39feb4bdf676d2e1c74df5039422a8441759f
(cd "$PART";sha256sum -c PAIR5-PARTITIONS-V3-ACCEPTED.sha256 >/dev/null;sha256sum -c FBMarkedSingletonPartitionsV3_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBMarkedSingletonPartitionsV3_2039.status.txt;done)
test "$(sha256sum "$PART/FBMarkedSingletonPartitionsV3_2039.olean"|cut -d' ' -f1)" = d279c25b241b006637ea62ba758fb03400e260f2ad4c85a28d2e4eb5e0607a64
test "$(sha256sum "$PART/FBMarkedSingletonPartitionsV3_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 1a776da110cc6c77a277b6de41b7080d53e1799478f518dea0fab93654081223
test "$(sha256sum "$PART/PAIR5-PARTITIONS-V3-ACCEPTED.sha256"|cut -d' ' -f1)" = 0e78745e0f7ec4e7c56fdf2acdba8e9c9c7ef5225e48cf2ca19242d11a817ea7
test "$(sha256sum "$S/FBVariableGroupKernelV2_2039.lean"|cut -d' ' -f1)" = fef7bab26e300473767c0b3f5cfad73ead58d75b04ca90012a21567c56eb90b6
test "$(sha256sum "$S/FBVariableGroupKernelV2_2039Type.lean"|cut -d' ' -f1)" = 38fdcbb683c03abe6c1528913fab266010be121af7115bee45eff24ec0d0dec0
(cd "$FAILVAR";sha256sum -c FBVariableGroupKernelV2_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILVAR/FBVariableGroupKernelV2_2039.FAILED.sha256"|cut -d' ' -f1)" = 0be69be7f511057ec677bf1b11d8518498b2a4d7dcfa92f143ac0f60e54ab5d3
grep -Fx 'strict_exit=1' "$FAILVAR/FBVariableGroupKernelV2_2039.status.txt"
(cd "$VARSRC";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$VARSRC/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 5a76944c80c560967eb265e4a31968fbd918fb2f4675116ecabc5736cf36ecc5
test "$(sha256sum "$VARSRC/FBVariableGroupKernelV3_2039.lean"|cut -d' ' -f1)" = f44bed219d1dd6d36fa1505a4f36ce60c8db88c3634fe2f89eb2b20c0a7d564d
test "$(sha256sum "$VARSRC/FBVariableGroupKernelV3_2039Type.lean"|cut -d' ' -f1)" = 23039c0227b9ee3e18a6dcf18591079c8b87df30a9bd01dbd967867bfc70b696
(cd "$FAILVAR3";sha256sum -c FBVariableGroupKernelV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILVAR3/FBVariableGroupKernelV3_2039.FAILED.sha256"|cut -d' ' -f1)" = a0dc7dfd5ac6b8f32b5103ef0ce33062582aeb4c67fe83b5bbe9db9ed69f3251
grep -Fx 'strict_exit=1' "$FAILVAR3/FBVariableGroupKernelV3_2039.status.txt"
(cd "$VARV4";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$VARV4/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 822ac773bb875f680e829ffcd282fae926c5020950b7d194298901ad47715347
test "$(sha256sum "$VARV4/FBVariableGroupKernelV4_2039.lean"|cut -d' ' -f1)" = 99eb334380db0c982817f79ee3caa9b5500c633fbed7d537a91a4c9330c41eed
test "$(sha256sum "$VARV4/FBVariableGroupKernelV4_2039Type.lean"|cut -d' ' -f1)" = b36f1f3569499ad30b9eabfee8420ab093e057e47afa533481aeb589d7d134bc
(cd "$FAILVAR4";sha256sum -c FBVariableGroupKernelV4_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILVAR4/FBVariableGroupKernelV4_2039.FAILED.sha256"|cut -d' ' -f1)" = 92ea3ea0a5ab57639aac79eec16d80a176cb744f64e825b31a2206542107e295
grep -Fx 'strict_exit=1' "$FAILVAR4/FBVariableGroupKernelV4_2039.status.txt"
(cd "$VARV5";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$VARV5/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = e4bc0440a0ab08c2ae9574730e86b4c84a54636bdd132f82662127ab04ff742e
test "$(sha256sum "$VARV5/FBVariableGroupKernelV5_2039.lean"|cut -d' ' -f1)" = 9e5a1d8ee6984b842874c4ae26a1a093bc37db5e6b0c4c654a1ab482b46e4ad8
test "$(sha256sum "$VARV5/FBVariableGroupKernelV5_2039Type.lean"|cut -d' ' -f1)" = 5c4070eec6c6649debf8c8cd8ff89145969e89b79278bcdcf8a39e01f7cbda4c
(cd "$VAR";sha256sum -c PAIR5-VARIABLE-V5-ACCEPTED.sha256 >/dev/null;sha256sum -c FBVariableGroupKernelV5_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBVariableGroupKernelV5_2039.status.txt;done)
test "$(sha256sum "$VAR/FBVariableGroupKernelV5_2039.olean"|cut -d' ' -f1)" = d99e111f6185437a6f2ec640be3674107fa469001a6886d2c614f28e87debb25
test "$(sha256sum "$VAR/FBVariableGroupKernelV5_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = abb09089cb0c749a7966b61b747e44f76c25dcd58d7a84eb21adef8664bf57e2
test "$(sha256sum "$VAR/PAIR5-VARIABLE-V5-ACCEPTED.sha256"|cut -d' ' -f1)" = ea3941fda8827616d6be47154bbc66fdee3267b9df25bc331b2662b218a8e42d
test "$(sha256sum "$S/FBDirectSumKernelsV2_2039.lean"|cut -d' ' -f1)" = b78d4203d52241b8589d9de0d766bbabb9ae274b15bd0273ae0de9240007fd05
test "$(sha256sum "$S/FBDirectSumKernelsV2_2039Type.lean"|cut -d' ' -f1)" = e9dc7a388428abfb4288c8278a930291d34047de931f3c6a956483a09a79ca1f
(cd "$FAILDS";sha256sum -c FBDirectSumKernelsV2_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILDS/FBDirectSumKernelsV2_2039.FAILED.sha256"|cut -d' ' -f1)" = f6f51b34f3912ccf906cc9eb218b8bc2ce862b40305b5db3cbd1b7e7ecc62c3e
grep -Fx 'strict_exit=1' "$FAILDS/FBDirectSumKernelsV2_2039.status.txt"
(cd "$DSSRC";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$DSSRC/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = ef568962bdbfd430881567fda022eb0bd0512520eaa75d3c6180c639a20554ac
test "$(sha256sum "$DSSRC/FBDirectSumKernelsV3_2039.lean"|cut -d' ' -f1)" = 98e358f61d140d6a67f7a67f406096428cfa15776bee4d720da92ee36e6486c5
test "$(sha256sum "$DSSRC/FBDirectSumKernelsV3_2039Type.lean"|cut -d' ' -f1)" = be1f0fa406de9b2ecb0f85b5509e781ffd78d4c6b43f5dfcf813ff9ecd8aa592
(cd "$DS";sha256sum -c PAIR5-DIRECTSUM-V3-ACCEPTED.sha256 >/dev/null;sha256sum -c FBDirectSumKernelsV3_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBDirectSumKernelsV3_2039.status.txt;done)
test "$(sha256sum "$DS/FBDirectSumKernelsV3_2039.olean"|cut -d' ' -f1)" = de2bc61609d0c6488b00d1fd52fbbf44e20a9db0199b21d9cd0eefc3e4c7621f
test "$(sha256sum "$DS/FBDirectSumKernelsV3_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 933c390a6384ed9a66831e3a767c22e980c1860b88c9ca275244b0e874baece4
test "$(sha256sum "$DS/PAIR5-DIRECTSUM-V3-ACCEPTED.sha256"|cut -d' ' -f1)" = b032ddb7b865fafcca4d1337e4d9366ec85746c5178ca282845fdaf03c1942af
(cd "$LITSRC";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$LITSRC/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 6f1154e1b2af0230fe46cafbe57feffed1fb7dfe05bce67a728b2629ce4e4228
test "$(sha256sum "$FB/FBPair5LiteralColorSolve.lean"|cut -d' ' -f1)" = 42d5082bd5d3f6c32a26d90e4e240c956d06647fb9fddfaf044bfe762b6c15d6
test "$(sha256sum "$LITSRC/FBPair5LiteralColorSolveV2_2039.lean"|cut -d' ' -f1)" = 3cffd5e8d70f5f9cc320b455f87d72fdb1c08ba90307951bf6fda402de1f5d28
test "$(sha256sum "$LITSRC/FBPair5LiteralColorSolveV2_2039Type.lean"|cut -d' ' -f1)" = 41eecdabe805bfc07d0f87a5c1087897a03d4a4c5321b1a3a715a2ad88c6e487
(cd "$LIT";sha256sum -c PAIR5-LITERALSOLVE-V2-ACCEPTED.sha256 >/dev/null;sha256sum -c FBPair5LiteralColorSolveV2_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBPair5LiteralColorSolveV2_2039.status.txt;done)
test "$(sha256sum "$LIT/FBPair5LiteralColorSolveV2_2039.olean"|cut -d' ' -f1)" = fae1a274bd98eaab84d7d378e48a5928ae2ba44a02be676c9db9579a9f4e08e5
test "$(sha256sum "$LIT/FBPair5LiteralColorSolveV2_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = bda984696d184a3dbceac3d02bd5cb13066109ccbd2206b949a7d9e4fba5feab
test "$(sha256sum "$LIT/PAIR5-LITERALSOLVE-V2-ACCEPTED.sha256"|cut -d' ' -f1)" = 2e1656cf48a76da13c047398d8749b4e1fcda888dae33527e691bd7d05db998f
(cd "$PHYS";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$PHYS/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 4df28dbb76460018e839f876a701e15f16ad91424f799c92b97bf46072c13617
test "$(sha256sum "$FB/FBPair5ActualSource.lean"|cut -d' ' -f1)" = cb80a7720e541100de6cfc688300afcca5b2d66096ecede50443ef5f8b52e473
test "$(sha256sum "$PHYS/FBPair5ActualSourceV2_2039.lean"|cut -d' ' -f1)" = e234816cd8d4968db026aec76a868f5182ee267468fd4a6f5853b44f88345abc
test "$(sha256sum "$PHYS/FBPair5ActualSourceV2_2039Type.lean"|cut -d' ' -f1)" = 7c06190f8ffaeb40a7b7351897411b800371a20c4cd6615bc77c66f87c59d73f
(cd "$FAILPHYS";sha256sum -c FBPair5ActualSourceV2_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILPHYS/FBPair5ActualSourceV2_2039.FAILED.sha256"|cut -d' ' -f1)" = e97d61aff80cff8f043ed56efa956a37174845694997831a8e96a3a6a8dcb648
grep -Fx 'strict_exit=1' "$FAILPHYS/FBPair5ActualSourceV2_2039.status.txt"
(cd "$PHYS3";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$PHYS3/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = f5a2357b61cc57b3d67077ca47f6085ccc2ff3a066aef0a8e3c79021cd2b64be
test "$(sha256sum "$PHYS3/FBPair5ActualSourceV3_2039.lean"|cut -d' ' -f1)" = a677b4611acee682c82097f663c4d877ef97cc1c8a7b3c7f95077cbaaead54a6
test "$(sha256sum "$PHYS3/FBPair5ActualSourceV3_2039Type.lean"|cut -d' ' -f1)" = 80cc53968a92c7e4e1a7da7d0edfc0c2f89871679697fe75a648bc35a9c24790
(cd "$FAILPHYS3";sha256sum -c FBPair5ActualSourceV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILPHYS3/FBPair5ActualSourceV3_2039.FAILED.sha256"|cut -d' ' -f1)" = 9a738ce60dcccdced4bb3d55dd4d22a74debf56df9e02657aa949912276002e6
grep -Fx 'strict_exit=1' "$FAILPHYS3/FBPair5ActualSourceV3_2039.status.txt"
(cd "$PHYS4";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$PHYS4/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 05f2e265c496159d7078f4a95d5028162077fb7ae85a7c631a662a4372c71314
test "$(sha256sum "$PHYS4/FBPair5ActualSourceV4_2039.lean"|cut -d' ' -f1)" = 3f2dfb605f4f7e4af00587bcf4ba6d6ad34c4cdaf3bceb2c5c3d658222c5e397
test "$(sha256sum "$PHYS4/FBPair5ActualSourceV4_2039Type.lean"|cut -d' ' -f1)" = 16d96d1e2182dc1d3cc32b08fa039f585a84f9af7dc8ed087d280aad684519ae
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBPair5ActualSourceV4_2039)
counts=(7)
for n in "${mods[@]}";do cp "$PHYS4/$n.lean" "$PHYS4/${n}Type.lean" "$W/";done
cp "$PHYS4/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s
lean_cap_mib=%s
disk_available_bytes=%s
max_modules=%s
prior_pair5_replayed=0
physical_rank_test=none
' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$LIT:$DS:$VAR:$PART:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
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
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > PAIR5-ACTUALSOURCE-V4-ACCEPTED.sha256
