#!/bin/bash
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/row124-pair6-source2039
FB=$R/h3-dot-fb-lead
[[ $# -eq 1 && ! -e "$1" && ${H3_ROW124_PAIR6_V8_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 5b3b8e0a21f4bb87a4426720861b2e86d3a99a791b8607e91b2b74e8d0c1214c
test "$(sha256sum "$S/FBV4SingletonFreeLocalV8Candidate2039.lean"|cut -d' ' -f1)" = e7e4da90a43f144481a124af5a69e589be2c48e0bb0c054d803d17a66b0568bc
test "$(sha256sum "$S/FBV4SingletonFreeLocalV8Candidate2039Type.lean"|cut -d' ' -f1)" = 7f86bb67ff7922be28a4e97a6689f040a469ac5a8a329066ae2981877f7ef02f
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.lean"|cut -d' ' -f1)" = e2d6430dbc84fc7033eff5b4296644f71fc4f9765b457f61c091cc229c10a34b
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.olean"|cut -d' ' -f1)" = b864367ce4a28befb2744ca20701e2240b1a3fe6a8dcf44e267766e30a465c11
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.strict.log"|cut -d' ' -f1)" = f521c15a820d405f536c982cdb277ac06b29f8e7eb4b1b8291fec71c41dc8a2c
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.kernel.log"|cut -d' ' -f1)" = 8444e7b0412547f37616910442eea49415423bd63c18a7d25ee707053162e060
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.type.log"|cut -d' ' -f1)" = 20e4105232a3077970cd0c750dd4103ebf6539654dcbe69e4becda6387725c3a
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.strict.stats"|cut -d' ' -f1)" = 4e0b5f5807300c06a77240fb2795cea3f431af6fa5561df8ba4c7d3f445f88da
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.kernel.stats"|cut -d' ' -f1)" = a886e15b1f2e4195f870b5beba039ef47cfbcf0ece44dc904651eb7faf7d3ee0
test "$(sha256sum "$FB/FBV4LocalOriginalTemplateV5_2039.type.stats"|cut -d' ' -f1)" = ae9f2ccd377982619ee17ea3b999a39bbf00043e0fde29d3a853b5ca9c9a297b
test "$(sha256sum "$FB/FBV4ActualFiniteLayoutV3.lean"|cut -d' ' -f1)" = bb1b37592136cbf20123f2c51bf830c813b721f37d416e29cb1de5dcc001dbd0
test "$(sha256sum "$FB/FBV4ActualFiniteLayoutV3.olean"|cut -d' ' -f1)" = 86fab63d6bb538be845b9657ce776763188257cc4e9b1fa699ad39f8574a01a7
test "$(sha256sum "$FB/FBV4ActualFiniteLayoutV3.strict.log"|cut -d' ' -f1)" = de0c036e3c97cfd4b6141edc2114af2bb3a771bb717354ad196aea152e2159b3
test "$(sha256sum "$FB/FBV4ActualFiniteLayoutV3.kernel.log"|cut -d' ' -f1)" = ed0ea7152889c94fee2047ab7247042ec992249eb82dfad4655509305aa64d05
test "$(sha256sum "$FB/FBV4ActualFiniteLayoutV3.type.log"|cut -d' ' -f1)" = 32d8dc8ddef763bf41e24a9272d9a571899869be31f71f3b931dbd9903610788
test "$(sha256sum "$FB/FBAugmentMatrix.lean"|cut -d' ' -f1)" = aa057eca265c01f339fcb396e1279a352c368b4634df21e70792e9a0310d4b4c
test "$(sha256sum "$FB/FBAugmentMatrix.olean"|cut -d' ' -f1)" = 6f4cd880381fed0d240a2f237e583e41aba7a953a876598edab6fb71859a92fb
test "$(sha256sum "$FB/FBAugmentMatrix.strict.log"|cut -d' ' -f1)" = a1acf3ccccbc5609a43d068f1e7ba0ef0b49c783e7df4365300731d515ab75a0
test "$(sha256sum "$FB/FBAugmentMatrix.kernel.log"|cut -d' ' -f1)" = 0d2d06ce44894b34711d606042b9b727786681b45a31aa784cf62a2ce9a6e90e
test "$(sha256sum "$FB/FBAugmentMatrix.type.log"|cut -d' ' -f1)" = d7b88cdaf14a86af9126259a1f946987e9c0c92ae8369ce420973794bba0c837
test "$(sha256sum "$FB/FBAugmentMatrix.strict.stats"|cut -d' ' -f1)" = a9adea90885da50b4d45b46a8076dd1c7d03315bd5e14daba23f9d8de3ca0977
test "$(sha256sum "$FB/FBAugmentMatrix.kernel.stats"|cut -d' ' -f1)" = af99dd029c817e31f6d5b803f36fa0dce8a7d44b4e9f5dbb19b397d29c6601ef
test "$(sha256sum "$FB/FBAugmentMatrix.type.stats"|cut -d' ' -f1)" = 56777194315f4b549fc8e782ce60f8838f1b5085b0d7f8c849e61baf7ae62b86
test "$(sha256sum "$FB/FBV4SingletonFreeLocalV7_2039.lean"|cut -d' ' -f1)" = c683ac6dce8c4ae86f3c46d81355f2158e5ba703f3be1c1cd659748b63727c2e
test "$(sha256sum "$FB/FBV4SingletonFreeLocalV7_2039.strict.log"|cut -d' ' -f1)" = baade9ba018931f3bb12b4b1f53729aed97adf8bc81c93c58193ddc7d8fd3aad
test "$(sha256sum "$FB/FBV4SingletonFreeLocalV7_2039.strict.stats"|cut -d' ' -f1)" = 5b5cb1f6bafdad04be65e91a355d7b7b1bc6974ba47424c47a942a62a324e866
test "$(sha256sum "$FB/FBV4SingletonFreeLocalV7_2039Type.lean"|cut -d' ' -f1)" = 5269d0bdd74c5519f9b346f9e6cd0a43948bde15458eb08ba7520201ae05adee
grep -Fx "replaying FBV4LocalOriginalTemplateV5_2039" "$FB/FBV4LocalOriginalTemplateV5_2039.kernel.log"
grep -Fx "replaying FBV4ActualFiniteLayoutV3" "$FB/FBV4ActualFiniteLayoutV3.kernel.log"
grep -Fx "replaying FBAugmentMatrix" "$FB/FBAugmentMatrix.kernel.log"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBV4SingletonFreeLocalV8Candidate2039)
counts=(1)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s
lean_cap_mib=%s
disk_available_bytes=%s
max_modules=%s
prior_pair6_v7_replayed=0
physical_rank_test=none
' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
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
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > PAIR6-V8-CANDIDATE-ACTUAL-ACCEPTED.sha256
