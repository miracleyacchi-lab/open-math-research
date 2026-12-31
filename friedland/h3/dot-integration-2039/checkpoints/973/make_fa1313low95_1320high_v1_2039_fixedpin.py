from pathlib import Path
from hashlib import sha256
W=Path(__file__).resolve().parent;I=W.parent/'h3-dot-integration-verified'
def H(p):return sha256(p.read_bytes()).hexdigest()
def pinned(p,h):
 assert H(p)==h,(p,H(p),h)
 return p.read_text()
def once(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b,1)
D=I/'fa1313-middle-rank-band-2039-v1'
source=pinned(D/'FASelected1313MiddleRankBand2039.lean','e95efea940e268c7b0d7f70afb9687dd9cabf0bb8ce85d453c660c6dccf9cf16')
ty=pinned(D/'FASelected1313MiddleRankBandTypeAudit2039.lean','075d23f1531269e506a176f42e6314916d7ae9897c3bb4a59c9600412755d7a3')
m='FASelected1313Low9597RankBandV1_2039';ns='FA1313Low9597RankBand2039'
source=once(source,'import FASelected1313DirectFastRow105Paid2039\nimport FASelected1313DirectFast106108Batch01Paid2039\nimport FASelected1313DirectFast106108Batch02Paid2039\n','import FinitePostDPGridPaidChecksOr2039\nimport FA1313JDirect96ActualPaid2039\n')
source=once(source,'[FA1313DirectFast1052039.paid1052039,FA1313DirectFast106108Batch012039.paidRecord2039,FA1313DirectFast106108Batch022039.paidRecord2039]','[FA1313JDirect96ActualPaid2039.paid962039]')
source=source.replace('FA1313MiddleRankBand2039',ns).replace('104','95').replace('109','97')
ty=ty.replace('FASelected1313MiddleRankBand2039',m).replace('FA1313MiddleRankBand2039',ns).replace('104','95').replace('109','97')
orig={
 'FASelected1320HighRankBandAV1_2039.lean':'a078dd72839cce06c6ae59e47dcb2ab0ecc5a25ed3f9a8bf8b15846dc78af23d',
 'FASelected1320HighRankBandAV1_2039Type.lean':'eba53abf5bf1868ffd7cb54a7300adc62a26849c99f4ba6e8a7b022c363f4c4b',
 'FASelected1320HighRankBandBV1_2039.lean':'b064072f8f25ea69664a86b7ca22256ae106a664cc9083c5ae3f938caeb43caf',
 'FASelected1320HighRankBandBV1_2039Type.lean':'e973e6fcf77ce980f869a02340332fb7376873953824c391b7b70ffe51dac975',
}
for n,h in orig.items():pinned(W/n,h)
orig[m+'.lean']=sha256(source.encode()).hexdigest()
orig[m+'Type.lean']=sha256(ty.encode()).hexdigest()
v=pinned(W/'run_fa1321_high_bands_v2.sh','28f64fd1f26a919a1adeab071b01b87bdd28f610039e41a0fb4826faad481848')
head="""[ "${H3_FA_NEXT_RANK_BAND_APPROVED:-}" = 1 ] && [ "$#" -eq 1 ] || { echo 'explicit single approved new rank band required';exit 20; }
case "$1" in
 FASelected1313Low9597RankBandV1_2039|FASelected1320HighRankBandAV1_2039|FASelected1320HighRankBandBV1_2039) ;;
 *) echo 'not an authorized exact source module';exit 20;;
esac
"""
v=once(v,'set -euo pipefail\n','set -euo pipefail\n'+head)
v=once(v,'"$mem" -ge 6500000','"$mem" -ge 7500000')
sourcepins='(cd "$W"; sha256sum -c - <<\'NEXTSOURCES\'\n'+''.join(h+'  '+n+'\n' for n,h in orig.items())+'NEXTSOURCES\n)\n'
v=once(v,'exec 9>"$R/h3-dot-lean.lock";flock -w 120 9\n',sourcepins+'''# Only [95,97] needs the actual original JDirect subgraph.
if [[ "$1" == FASelected1313Low9597RankBandV1_2039 ]];then
 while IFS='|' read -r d man hash;do
  dir="$I/$d"
  (cd "$dir";printf '%s  %s\\n' "$hash" "$man"|sha256sum -c -;sha256sum -c "$man" >/dev/null)
  EXTRA="$EXTRA:$dir"
 done <<'JDEPENDENCIES'
finite-postDP-generic-producer-adapter-2039-v1|GENERIC-PRODUCER-ADAPTER-ACCEPTED.sha256|38eca2f539b6838083063d816fd7670ef262350a9787dd183bde001fb97ab188
fa1313-jdirect96-paid-2039-v1|JDIRECT-PAID96-ACCEPTED.sha256|e0f7599160a9f67973667dc3d30a94ff27450b649b02ceb9295a16392673ae02
fa-jdirect-low-selected-stage001-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|89b4ea29ba6c801023a6af3fba55230004f4e2516f67e5f46cba2627bc3fa965
fa-jdirect-low-selected-stage002-K240-recovery-2039-v2|UNIFORM-STAGE-ACCEPTED.sha256|0432faea3a644ad5fc1a7ef6fb9b6397c8ab79d3a2874de36c38ea40e1681bb5
fa-jdirect-low-selected-stage003-2039-v1|UNIFORM-STAGE-ACCEPTED.sha256|4702966d6340da7a805ca640847acbfef4aa7ab243e623821beb46b74e9b7a80
JDEPENDENCIES
fi
exec 9>"$R/h3-dot-lean.lock";flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
''')
v=once(v,'start=$SECONDS\n',"""gate(){ awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo; test "$(df -Pk "$W"|awk 'NR==2{print $4}')" -ge 1677722; }
audit(){ python3 - "$1" "$2" <<'PYAUDIT'
from pathlib import Path
import re,sys
s,l=map(lambda x:Path(x).read_text(),sys.argv[1:])
assert not re.search(r'error:|sorryAx|Lean\\.ofReduceBool',l)
found=list(re.finditer(r"depends on axioms:\\s*\\[([^\\]]*)\\]|does not depend on any axioms",l,re.S))
assert len(found)==len(re.findall(r'^\\s*#print axioms\\s+',s,re.M)) and len(found)>0
for m in found:
 if m.group(1):assert {a.strip() for a in m.group(1).split(',')}<={'propext','Classical.choice','Quot.sound'}
PYAUDIT
}
start=$SECONDS
""")
v=once(v,'for T in "${todo[@]}";do\n','for T in "${todo[@]}";do\n  gate || { echo RESOURCE_GATE;exit 2; }\n')
v=once(v,'[[ "$a" == 0 ]] || exit "$a"\n','[[ "$a" == 0 ]] || exit "$a"\n  audit "$T.lean" "$T.strict.log";gate || exit 2\n')
out={m+'.lean':source,m+'Type.lean':ty,'run_fa1313low95_1320high_v1_2039.sh':v}
for name in out:assert not (W/name).exists(),name
for name,s in out.items():
 p=W/name
 with p.open('x',encoding='utf-8') as f:f.write(s)
 print(name,H(p))

