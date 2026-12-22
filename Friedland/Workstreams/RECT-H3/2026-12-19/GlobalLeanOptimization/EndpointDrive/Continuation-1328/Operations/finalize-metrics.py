from pathlib import Path
import math,collections,csv,json
p=Path('h3-publish-1328')
rows=list(csv.DictReader((p/'METRICS.tsv').open(),delimiter='\t'))
e=[json.loads(l) for l in (p/'Operations/EVENTS.jsonl').read_text().splitlines()]
v=collections.Counter(x['status'] for x in e)
t=json.loads((p/'Operations/TICKET-STATUS.json').read_text())
print('Sealed paired receipts:',len(rows))
for k in ('strict','audit','kernel'):
 vtime=sum(float(r[k+'_s']) for r in rows); rss=max(int(r[k+'_peak_kib']) for r in rows)
 print(f'{k} total successful {vtime:.3f} s, peak {rss} KiB')
print('Dispatcher log event counts:',dict(sorted(v.items())))
try:
 print('Ticket statuses:',dict(collections.Counter(x['status'] for x in t)))
except (TypeError,KeyError):
 print('Ticket summary shape:',type(t).__name__)
print('Guard holds, all dispatched {:.3f} s; guard pre-entry waits {:.3f} s (not wall elapsed)'.format(sum(x.get('hold_s',0) for x in e),sum(x.get('external_wait_s',0) for x in e)))
print('First/last recorded event elapsed {:.3f} s'.format(max(x['t'] for x in e)-min(x['t'] for x in e)))
