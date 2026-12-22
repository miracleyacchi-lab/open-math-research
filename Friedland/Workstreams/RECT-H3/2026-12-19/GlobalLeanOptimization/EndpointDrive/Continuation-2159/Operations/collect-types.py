from pathlib import Path
import re,csv,json
r=Path.cwd();p=r/'h3-publish-2159'
events=[json.loads(x) for x in (r/'h3-dispatch-2159/events.jsonl').read_text().splitlines()]
out=[]
for x in events:
 if x['status']!='accepted' or 'fresh-selection' in x['id']:continue
 m=x['module']
 if not any(t in m for t in ('BelowQ','Odd6Short','OddFour','OddShortTail','OddTail91725','EvenT2Rank','Band91Window16Carry','Band91Window17Carry','Band91Window24Carry','Band91Window25Carry','Band91Window35Carry','Band91Window36Carry','Band91LiveAfter','X2Paper','X2FreshReceiverOut','X2FixedReceiverTarget','X2SameReceiverTop','X2FixedExceptionalActualReceiver','X2CotypeHallRankEnvelope','X2PlainH0','X2ActualPlainSecondaryBudget')):continue
 src=Path(json.loads((r/'h3-dispatch-2159/inbox'/f'{x["id"]}.json').read_text())['stage'])/(m+'.lean')
 s=src.read_text();out.append(f'=== {m} / {src.relative_to(r)} / SHA256 {x["source_sha256"]} ===')
 # Source contains exact namespace/type binders, local notation, all quantified hypotheses and proof.
 # No generated huge data modules are selected. Preserve full source rather than truncating dependent let types.
 out.append(s)
 out.append('')
(p/'Audit/DECLARATION-TYPES.txt').write_text('\n'.join(out))
