from pathlib import Path
import re
import sys
from collections import defaultdict
R=Path.cwd()
now=R/'h3-early-1140'; nowCentered=R/'h3-centered-1140'; latest=R/'h3-early-1057'; latestCenter=R/'h3-centered-1057'; oldCenter=R/'h3-centered-1034'; new=R/'h3-1034-early'; stage=R/'h3-1012-early'; rec=R/'h3-0945-early'; prior=R/'h3-0922-early'; old=R/'h3-0857-early'; p=R/'h3-publish-0453'
paths=[now,nowCentered,latest,latestCenter,new,oldCenter,stage,rec,prior,old,old/'legacy223-original/obj',old/'wing4-original/obj',p/'ThirdClosure',p/'Official/EarlyAnchors',p/'Official/NormalAnchors',p/'Official/Packet',R/'h3-publish-0412/OfficialLegacyScopes',R/'h3-publish-0412/OfficialScope',R/'h3-publish-0412/OfficialThin',R/'h3-d2-recovery-0330/foundation-verified',R/'h3-p38-recovery-0412/targeted-roots/Continuation-1854/restored/Endpoints/Verified',R/'h3-toolchain-0330/mathlib4/.lake/build/lib/lean', *[Path(x) for x in (R/'h3-toolchain-0330/LEAN_PATH').read_text().strip().split(':')]]
sources=[now,nowCentered,latest,latestCenter,new,oldCenter,stage,rec,prior,old,p/'ThirdClosure',p/'ThirdClosure/AllocationCustody']
targets=['EarlyThirdGridFromQuotas100','EarlyThirdGroupBalance100','ThirdGridReceiptBridgeNext','ThirdOfficialAfterRestored387Ends','ThirdHistoricalNegative387Next','ThirdAllocationPacketDispatchNext']
headers={}
for f in [p/'OfficialReplay/P38-headers-last.tsv',R/'h3-publish-0857/OfficialReplay/Phase5-headers.tsv']:
    for line in f.read_text().splitlines():
        q,kind,deps=line.split("\t",2)
        if kind in ("true","false"):
            headers[Path(q).resolve()]=list(dict.fromkeys(deps.split(",")))
vis=set(); missing=defaultdict(set); pending=[]
def walk(m,parent):
    if m in vis: return
    vis.add(m)
    obj=next((r/(m.replace('.','/')+'.olean') for r in paths if (r/(m.replace('.','/')+'.olean')).is_file() and (r not in (latest,latestCenter,new,oldCenter,stage) or (r/(m+'.accepted')).is_file())),None)
    if obj:
        for d in headers.get(obj.resolve(),[]):
            if d: walk(d,m)
        return
    src=next((r/(m+'.lean') for r in sources if (r/(m+'.lean')).is_file()),None)
    if src is None: missing[m].add(parent); return
    for d in re.findall(r'^import (\S+)', src.read_text(), re.M): walk(d,m)
    pending.append(m)
for t in (sys.argv[1:] or targets):walk(t,'target')
for m, parents in sorted(missing.items()): print(f'MISSING\t{m}\t{",".join(sorted(parents))}')
for m in pending:print(f'ORDERED\t{m}')
