from pathlib import Path
import re,csv,json
r=Path.cwd();p=r/'h3-publish-2113'
events=[json.loads(x) for x in (r/'h3-dispatch-2113/events.jsonl').read_text().splitlines()]
out=[]
for x in events:
 if x['status']!='accepted' or 'fresh-selection' in x['id']:continue
 m=x['module']
 if not any(t in m for t in ('GeneralEvenT2','Odd7Short','BelowSplit','RankThreshold','FirstAxis44Empty','FirstAxis45Empty','FirstAxis556Grid','FirstAxis556Cut','SparseTangentPacked','PureRosterCycle','PureOddRoster','ConstantPureDemand','Window13Carry','Window14Carry','Window23Carry','Window24Carry','Window34Carry','Window35Carry','Band91LiveAfter','CapacityOneRaw','NativeLocalWitness','NativeRankFromActive','ConstrainedEligibleProfile','LiteralYRank','ActualShortPrimary','ShortUnscaledColumn','ShortScaledColumn','NativeMassGuard','NativeMassOneRaw','SelectProjectedOutgoing','AugmentedLeadingFixedY')):continue
 src=Path(json.loads((r/'h3-dispatch-2113/inbox'/f'{x["id"]}.json').read_text())['stage'])/(m+'.lean')
 s=src.read_text();out.append(f'=== {m} / {src.relative_to(r)} / SHA256 {x["source_sha256"]} ===')
 # Source contains exact namespace/type binders, local notation, all quantified hypotheses and proof.
 # No generated huge data modules are selected. Preserve full source rather than truncating dependent let types.
 out.append(s)
 out.append('')
(p/'Audit/DECLARATION-TYPES.txt').write_text('\n'.join(out))
