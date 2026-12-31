#!/usr/bin/env python3
"""Source-only new official width trim runner from accepted F36 import prefix."""
from pathlib import Path
import hashlib,subprocess
S=Path(__file__).resolve().parent
R=S.parent.parent
H=lambda b:hashlib.sha256(b).hexdigest()
old=S/'run_fa_old_guideV2_2039.sh'
s=old.read_text();assert H(s.encode())=='a28c09d2607e95d98e6da1989108b29b53b39c10231cb80a7b063ed8d517fc19'
def once(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b,1)
i=s.index('case "$M" in');j=s.index('check(){',i)
s=s[:i]+'''case "$M" in
 FAOldGuideWidthTrimV1_2039|FAOldGuideWidthTrimV1_2039Type) ;;
 *) echo 'only generic width trim';exit 20;;
esac
'''+s[j:]
i=s.index('if [[ "$M" != FAOldGuideV1_2039* ]];then');j=s.index('prefix=""',i)
s=s[:i]+'''check "$S/FAOldGuideWidthTrimV1_2039.lean" 5e15787dd655db4aeeab13c2f67a07f3d119c005867b8135338e57e3d69017e3
check "$S/FAOldGuideWidthTrimV1_2039Type.lean" c162ffe9850c2750c0d429580e6d6cdaea20e1b3c9981b23b4a9e03f50c7e7d0
'''+s[j:]
s=once(s,'if [[ "$M" != FAOldGuideV1_2039* ]];then prior FAOldGuideV1_2039;prior FAOldGuideV1_2039Type;fi\nif [[ "$MODE" == remaining ]];then prior FAOldGuideW13_39V1_2039;prior FAOldGuideW13_39V1_2039Type;fi',
'prior FAOldGuideV1_2039;prior FAOldGuideV1_2039Type')
generic=s
f36=R/'h3-dot-fa-graft2039/w1313-current-F36-typeonly-V2-source2039-v1/run_w1313_current_F36_typeonly_V2_actual2039.sh'
t=f36.read_text();assert H(t.encode())=='d73cbe2d6682cfa7b1f3fab302a6384ab8ee7bf0dfb511ad2de9b6b119272985'
prefix=t[:t.index('exec 9>')]
priorHead='test "$#" -eq 5 && test "$5" = parent-approved-actual-F36-typeonly-V2\nOUT=$1; SOURCESHA=$2; ACCEPTED=$3; ACCEPTEDSHA=$4; test -d "$OUT"\n'
head='''test "§{H3_FA_F36_TRIM_APPROVED:-}" = 1 && test "$#" -eq 1 || exit 20
# Parent must explicitly attest this is STILL the current F leaf before authorizing.
test "§{H3_CURRENT_FA_ROOT_SHA:-}" = d2d097e682e1addd25c724a0e2e7522fd623e67c19e3c231cf44f7c69d261bdf || exit 20
TARGET=$1
case "$TARGET" in
 FAOldGuideF36Trim5V1_2039|FAOldGuideF36Trim5V1_2039Type) NN=5;;
 FAOldGuideF36Trim15V1_2039|FAOldGuideF36Trim15V1_2039Type) NN=15;;
 *) echo 'only one current F36 trim';exit 20;;
esac
GUIDE=$(cd "$(dirname "$0")";pwd);WORKSPACE=$(cd "$GUIDE/../..";pwd);cd "$WORKSPACE"
OUT="$WORKSPACE/h3-dot-integration-verified/w1313-combined-current-F36-latest154-2039-v1"
SOURCESHA=b071b8ab676c78075004f8610c67212b50a4e103d6f3f2c4a7cddd80e7383d2e
ACCEPTED="$WORKSPACE/h3-dot-fa-graft2039/W1313All8IndependentSelectedStagesActual2039.json"
ACCEPTEDSHA=a1f846aa406f50a7975a3382c0e630066be60b77c31d3cdeef50d30e0e671be4
test -d "$OUT"
'''.replace('§{','ドル{').replace('ドル{',chr(36)+'{')
prefix=once(prefix,priorHead,head)
# Keep all exact original F36 import checks, including all eight selected incidence stages and F154 paths.
check='''check(){ printf '%s  %s\\n' "$2" "$1"|sha256sum -c - >/dev/null; }
check "$OUT/COMBINED-LATEST-F36-ACTUAL-ACCEPTED.sha256" 763330aed7849845b148188c91c8610727b216aaadc6aa605646f9aef27c4204
(cd "$OUT";sha256sum -c COMBINED-LATEST-F36-ACTUAL-ACCEPTED.sha256 >/dev/null)
check "$OUT/FA1313CurrentFPartialTrimFinal36_2039.olean" d2d097e682e1addd25c724a0e2e7522fd623e67c19e3c231cf44f7c69d261bdf
check "$GUIDE/FAOldGuideWidthTrimV1_2039.lean" 5e15787dd655db4aeeab13c2f67a07f3d119c005867b8135338e57e3d69017e3
check "$GUIDE/FAOldGuideWidthTrimV1_2039Type.lean" c162ffe9850c2750c0d429580a25f5f3542209e226e0496adbbab8cea82e19678
'''
# Exact Type SHA correction (not the unrelated F port pin).
check=check.replace('c162ffe9850c2750c0d429580a25f5f3542209e226e0496adbbab8cea82e19678','c162ffe9850c2750c0d429580e6d6cdaea20e1b3c9981b23b4a9e03f50c7e7d0')
check+='''if [[ "$NN" == 5 ]];then
 check "$GUIDE/FAOldGuideF36Trim5V1_2039.lean" 674e2d8131d2434f6bbf60dc93743ca8b1cb80aa2d1e007ad30cb4436f61a116
 check "$GUIDE/FAOldGuideF36Trim5V1_2039Type.lean" 7f239361c21e07b91637e7287ede963c9adc387ca026830f99ad2a664f2355dc
else
 check "$GUIDE/FAOldGuideF36Trim15V1_2039.lean" 11dd425b301ab37fc20fd261c23cbea67ca077b033363dcf54ae2c7203d170f0
 check "$GUIDE/FAOldGuideF36Trim15V1_2039Type.lean" 4bc3da951da50312bc035f67c9423806d3c7595be8656c69cc104625b448322f
fi
prior(){ (cd "$GUIDE";sha256sum -c "$1.checksums" >/dev/null;grep -Fx exit=0 "$1.strict.exit";grep -Fx exit=0 "$1.kernel.exit"); }
for m in FAOldGuideV1_2039 FAOldGuideWidthTrimV1_2039 FAOldGuideW13_39V1_2039 FAOldGuideBatchAV1_2039;do prior "$m";prior "§{m}Type";done
if [[ "$NN" == 15 ]];then
 for m in FAOldGuideBatchBV2_2039 FAOldGuideBatchCV2_2039 FAOldGuideBatchDV2_2039;do prior "$m";prior "§{m}Type";done
fi
if [[ "$TARGET" == *Type ]];then prior "§{TARGET%Type}";fi
'''.replace('§{',chr(36)+'{')
# Add old-guide accepted provider checks only; reuse exactly their verified manifests.
guide=s[s.index('prefix=""'):s.index('prior(){')]
guide=guide.replace('prefix=""','OLDGUIDEPROVIDER=""',1).replace('prefix="$prefix:$p"','OLDGUIDEPROVIDER="$OLDGUIDEPROVIDER:$p"').replace('prefix="§{prefix#:}:$R1"'.replace('§{',chr(36)+'{'),'OLDGUIDEPROVIDER="§{OLDGUIDEPROVIDER#:}:$R1"'.replace('§{',chr(36)+'{'))
# Old-guide prefix contains "$S" only if source changed; verify it doesn't, avoiding old F36 variable S collision.
assert '"$S' not in guide
export=next(x for x in t.splitlines() if x.startswith('export LEAN_PATH='))
export=once(export,'"$OUT:','"$GUIDE:$OUT:')
export=once(export,':$R/h3-dot-base-recovery/base/old/math-full',':$OLDGUIDEPROVIDER:$R/h3-dot-base-recovery/base/old/math-full')
tail='''gate(){ test "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge 7864320 && test "$(df -B1 --output=avail "$R"|tail -1)" -ge $((1717986918+3*1024*1024)); }
exec 9>"$R/h3-dot-lean.lock";flock -n -x 9 || exit 21
gate || exit 2
cd "$V";source env65.sh
'''+export+'''
cd "$GUIDE";ulimit -s 262144
M="$TARGET"
[[ ! -e "$M.olean" && ! -e "$M.strict.log" && ! -e "$M.kernel.log" ]] || { echo immutable-attempt-exists;exit 22; }
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
start=$SECONDS
set +e
python3 "$MONITOR" 90 lean "§{opts[@]}" -o "$M.olean" "$M.lean" >"$M.strict.log" 2>&1;a=$?
set -e;printf 'exit=%s\\n' "$a" >"$M.strict.exit";cat "$M.strict.log";[[ "$a" == 0 ]] || exit "$a"
python - "$M" <<'PYAX'
import re,sys
from pathlib import Path
m=sys.argv[1];s=Path(m+'.lean').read_text();l=Path(m+'.strict.log').read_text()
assert not re.search(r'error:|sorryAx|Lean\\.ofReduceBool',l)
a=re.findall(r'depends on axioms:\\s*\\[([^\\]]*)\\]',l);none=l.count('does not depend on any axioms')
assert len(a)+none==s.count('#print axioms') and len(a)+none>0
for x in a:assert {t.strip() for t in x.split(',') if t.strip()}<={'propext','Classical.choice','Quot.sound'}
PYAX
gate || exit 2
remaining=$((150-(SECONDS-start)));((remaining>=10)) || exit 24
((remaining>100)) && remaining=100
set +e
python3 "$MONITOR" "$remaining" leanchecker -v "$M" >"$M.kernel.log" 2>&1;b=$?
set -e;printf 'exit=%s\\n' "$b" >"$M.kernel.exit";cat "$M.kernel.log";[[ "$b" == 0 ]] || exit "$b"
grep -Fx "replaying $M" "$M.kernel.log"
sha256sum "$M".{lean,olean,strict.log,strict.exit,kernel.log,kernel.exit} >"$M.checksums"
echo "ACTUAL exact current F36+width trim strict/K/std3 pass $M; Type separate."
'''.replace('§{',chr(36)+'{')
official=prefix+check+guide+tail
outputs={'run_fa_oldguide_width_trim_generic2039.sh':generic,'run_fa_oldguideF36_trim2039.sh':official}
for name,txt in outputs.items():
 assert subprocess.run(['bash','-n'],input=txt,text=True).returncode==0
if __name__=='__main__':
 for name in outputs:assert not (S/name).exists(),name
 for name,txt in outputs.items():
  with (S/name).open('x',encoding='utf-8') as f:f.write(txt)
  print(name,len(txt.encode()),H(txt.encode()))
