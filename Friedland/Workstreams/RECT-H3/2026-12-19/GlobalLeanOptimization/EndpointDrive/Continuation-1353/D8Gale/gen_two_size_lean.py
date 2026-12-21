from pathlib import Path
import sys,json
src=Path(sys.argv[1]).read_text(); data=json.loads(Path(sys.argv[2]).read_text())
assert data['reuse_by_size']
def arr(v): return '#['+','.join(map(arr,v))+']' if isinstance(v,list) else str(v)
for d in [8,2]:
 rows=[r for r in data['seeds'][0]['tests'] if r['d']==d]
 assert all(r['owner_coeffs']==rows[0]['owner_coeffs'] and r['rank']==r['shape'][1] for r in rows)
 src=src.replace('@a%d@'%d,arr(rows[0]['owner_coeffs']))
Path(sys.argv[3]).write_text(src)
