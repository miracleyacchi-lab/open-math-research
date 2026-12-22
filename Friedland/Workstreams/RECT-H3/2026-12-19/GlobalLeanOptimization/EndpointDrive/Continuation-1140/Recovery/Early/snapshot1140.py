"""Build a point-in-time Early dispatcher readback; never starts verification."""
from pathlib import Path
import csv,re,sys,json
r=Path.cwd(); q=r/'h3-dispatch-1140'; d=r/'h3-early-1140'
events=[json.loads(x) for x in (q/'events.jsonl').read_text().splitlines() if x.strip()]
times={e['id']:e['t'] for e in events if e['status']=='dispatched'}
w=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
w.writerow(['module','kind','dispatcher_status','job_ready','first_unaccepted_dependencies','queue_s','external_wait_s','guard_hold_s','source_sha256','object_sha256'])
for t in sorted([* (q/'inbox').glob('early-*.json'),* (q/'inbox').glob('centered-*.json')]):
 x=json.loads(t.read_text()); m=x['module']; s=Path(x['stage'])
 f=q/'log'/(t.stem+'.result.json')
 dep=[n for n in x['deps'] if not (s/(n+'.accepted')).is_file()]
 if f.is_file(): z=json.loads(f.read_text())
 elif t.stem in times:z={'status':'dispatched-no-result'}
 else:z={'status':'not-dispatched'}
 w.writerow([m,x['lane'],z['status'],not dep,','.join(dep),z.get('queue_s',''),z.get('external_wait_s',''),z.get('hold_s',''),x['source_sha256'],z.get('object_sha256','')])
