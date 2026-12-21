from pathlib import Path
import csv,re,datetime
d=Path(__file__).resolve().parent
q=d.parent.parent/'Pending/High'
rows=list(csv.DictReader((q/'RELINK-INPUTS.tsv').open(),delimiter='\t'))
rows.append(dict(new_module="OfficialHighAfterD7Relink1159"))
accepted=[]; reused=[]; missing=[]
for r in rows:
 m=r['new_module']
 if (d/'log'/f'{m}.passed-sha256').exists(): accepted.append(m)
 elif (d/'pins'/f'{m}.olean').exists() or (d/'log'/f'{m}.skip-verified-alias').exists(): reused.append(m)
 else: missing.append(m)
print('UTC',datetime.datetime.now(datetime.timezone.utc).isoformat())
print('new K',len(accepted),'reused',len(reused),'missing including final consumer',len(missing))
print('latest K:',accepted[-1])
for ty in ('strict','kernel'):
 p=d/'log'/f'{accepted[-1]}.{ty}'
 print(ty,p.read_text().strip())
print('next missing:',missing[0] if missing else 'none')
for f in ('one-module-run.log','grouped-run.log'):
 s=(d/f).read_text()
 waits=[int(x) for x in re.findall(r'wait_ms=(\d+)',s)]
 holds=[int(x) for x in re.findall(r'\b(?:hold_ms|held_ms)=(\d+)',s)] if f=='one-module-run.log' else [int(x) for x in re.findall(r'\bhold_ms=(\d+)',s)]
 print(f,'finished/acquired waits ms',sum(waits), (min(waits),max(waits)), 'finished holds ms',sum(holds),(min(holds),max(holds)))
print('final official consumer K:',not missing)
