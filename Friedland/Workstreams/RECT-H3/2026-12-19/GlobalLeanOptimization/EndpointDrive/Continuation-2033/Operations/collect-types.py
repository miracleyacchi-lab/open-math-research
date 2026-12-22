from pathlib import Path
import re,csv,json
r=Path.cwd();p=r/'h3-publish-2033'
events=[json.loads(x) for x in (r/'h3-dispatch-2033/events.jsonl').read_text().splitlines()]
out=[]
for x in events:
 if x['status']!='accepted' or 'fresh-selection' in x['id']:continue
 m=x['module']
 if not any(t in m for t in ('Cut2033','Grid2033','ShortShift','ShortRank','ScopeEmpty','FirstAxis44Empty','FirstAxis45Empty','PhysicalGeneric','SourceAll','JointPivot','JointY','GenericFrom','MassLabels','GNext','SingleRoster','PureRosterCycle','PureOddRoster','ConstantPureDemand','Window12Carry','Window13Carry','Window22Carry','Window33Carry','Band91LiveAfterEven','SparseTangentPacked')):continue
 src=Path(json.loads((r/'h3-dispatch-2033/inbox'/f'{x["id"]}.json').read_text())['stage'])/(m+'.lean')
 s=src.read_text();out.append(f'=== {m} / {src.relative_to(r)} / SHA256 {x["source_sha256"]} ===')
 # Source contains exact namespace/type binders, local notation, all quantified hypotheses and proof.
 # No generated huge data modules are selected. Preserve full source rather than truncating dependent let types.
 out.append(s)
 out.append('')
(p/'Audit/DECLARATION-TYPES.txt').write_text('\n'.join(out))
