#!/bin/bash
# One exact alias-to-broad orbit offer module, no old bank supply.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.."&&pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
I=$R/h3-dot-integration-verified; V=$R/h3-dot-base-recovery/base/v
S=$I/fb-v3-native-bank-defs-actual-2039-v1
Q=$R/h3-dot-fa-window/qr-flexible-rows-selected2039-v5
[[ $# == 1 && ${H3_FB_V3_BANK_OFFER_V6_PARENT_APPROVAL:-} == yes && ! -e "$1" ]] || exit 5
OUT=$1
(cd "$C";sha256sum -c OFFER-V6-SOURCE.sha256 >/dev/null)
test "$(sha256sum "$S/BANK-DEFS-ACTUAL-ACCEPTED.sha256"|cut -d' ' -f1)" = 8661992fb5c6f3f9a5817d62dda7993d66a3e9502094d0196848989718a06e92
(cd "$S";sha256sum -c BANK-DEFS-ACTUAL-ACCEPTED.sha256 >/dev/null;for x in strict_exit K_exit exact_type_exit exact_type_K_exit;do grep -Fx "$x=0" status.txt;done)
test "$(sha256sum "$S/SelectedActualFBV3BankDefs2039.olean"|cut -d' ' -f1)" = 643ea25a79b890490ebc1e83a501c440bbf299a337f9a2e4784c6480426386fe
test "$(sha256sum "$Q/QR-OWNED-CORE-V5-ACCEPTED.sha256"|cut -d' ' -f1)" = 58a13425a55bd5e3cdb3c716839905e9682afba077872b28da768167911bb63d
(cd "$Q";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 QROriginalOwnedCoreV5_2039.checksums QROriginalOwnedCoreV5_2039Type.checksums >/dev/null
 for x in QROriginalOwnedCoreV5_2039 QROriginalOwnedCoreV5_2039Type;do grep -Fx exit=0 "$x.strict.exit";grep -Fx exit=0 "$x.kernel.exit";done)
test "$(sha256sum "$Q/QROriginalOwnedCoreV5_2039.olean"|cut -d' ' -f1)" = 2a4f31b18f4d03658553dc598f7a31afc2249d52e9c7ff7e64be434f282cbeac
PRE=$I/fb-v3-native-bank-offer-v4-2039-v1
test "$(sha256sum "$PRE/OFFER-V4-FAILED.sha256"|cut -d' ' -f1)" = 36943b0d23190ef0e1b9bf0a4faf6ad476b92da886c653dc36a70211409daa64
(cd "$PRE";sha256sum -c OFFER-V4-FAILED.sha256 >/dev/null;grep -Fx strict_exit=1 status.txt;grep -Fx K_exit=not_run status.txt;test "$(grep -c 'error: unsolved goals' strict.log)" = 2)
PRE5=$I/fb-v3-native-bank-offer-v5-2039-v1
test "$(sha256sum "$PRE5/OFFER-V5-FAILED.sha256"|cut -d' ' -f1)" = 3e233f7c151433016ccbea884dc8a306fb1f69ce2f6ea251e1efd7bd48f12469
(cd "$PRE5";sha256sum -c OFFER-V5-FAILED.sha256 >/dev/null;grep -Fx strict_exit=1 status.txt;grep -Fx K_exit=not_run status.txt;test "$(grep -c 'error: Used ' strict.log)" = 2;! grep -q sorryAx strict.log)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock busy; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 6500000 && $disk -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$disk";exit 5; }
mkdir "$OUT";OUT=$(cd "$OUT"&&pwd)
n=FBV3NativeBankOfferV6_2039
cp "$C/$n.lean" "$C/${n}Type.lean" "$C/OFFER-V6-SOURCE.sha256" "$OUT/"
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=4000\nmax_modules=1\naccepted_replays=0\n' "$mem" "$disk" > "$OUT/resource-gate.txt"
cd "$V";source env65.sh
export LEAN_PATH="$OUT:$S:$Q:$I/selected-flexible-v4-2039-v2:$I/strong49-selected-2039-v1:$I/selected-DP29-stage-C2039-v1:$I/selected-DP29-stage-B2039-v1:$I/selected-DP29-stage-A2039-v1:$I/selected-finite-core-2039-v1:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH:$ROOT65/check65/local-objects" MIMALLOC_PURGE_DELAY=0
cd "$OUT";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
MON="$C/../run_monitored.py"
set +e
python3 "$MON" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > strict.log 2>&1;strict=$?
kernel=not_run;ty=not_run;tyK=not_run
if [[ $strict == 0 ]];then python3 "$MON" 65 leanchecker -v "$n" > kernel.log 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$MON" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > type.log 2>&1;ty=$?;fi
if [[ $ty == 0 ]];then python3 "$MON" 65 leanchecker -v "${n}Type" > type.kernel.log 2>&1;tyK=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\n' "$strict" "$kernel" "$ty" "$tyK" > status.txt
cat status.txt
if [[ $strict != 0 || $kernel != 0 || $ty != 0 || $tyK != 0 ]];then sha256sum *.txt *.log *.lean *.sha256 > OFFER-V6-FAILED.sha256;tail -30 strict.log;exit 6;fi
grep -Fx "replaying $n" kernel.log
grep -Fx "replaying ${n}Type" type.kernel.log
python3 - <<'PYAX'
import re
for log in ['strict.log','type.log']:
 s=open(log).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==2,(log,len(rows),none)
 for row in rows:
  names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
  assert not names-{'propext','Classical.choice','Quot.sound'},names
print('Both actual alias bridge theorem bodies standard3.')
PYAX
sha256sum *.txt *.log *.lean *.olean *.sha256 > OFFER-V6-ACTUAL-ACCEPTED.sha256
