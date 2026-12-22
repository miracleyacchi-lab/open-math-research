import sys,json,hashlib,os
from pathlib import Path
stage=Path(__file__).parent.resolve()
q=stage.parents[1]/'h3-dispatch-1140'/'inbox'
m=sys.argv[1]
priority=int(sys.argv[2])
deps=sys.argv[3:]
job=dict(lane='alloc',module=m,stage=str(stage),lean_path=(stage/'LEAN_PATH').read_text().strip(),deps=deps,priority=priority,source_sha256=hashlib.sha256((stage/(m+'.lean')).read_bytes()).hexdigest())
j=q/f"alloc-{m}{os.environ.get('SUFFIX','')}.json"
tmp=j.with_suffix('.tmp');tmp.write_text(json.dumps(job));tmp.rename(j)
