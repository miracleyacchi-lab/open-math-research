from pathlib import Path as P
import os,json,hashlib,subprocess as S,re
d=P(__file__).resolve().parent;env={**os.environ,'LEAN_PATH':str(d/'delta')+':'+os.environ['LEAN_PATH']};base=[P(z)for z in env['LEAN_PATH'].split(':')]
cs=json.loads((d/'input-and-raw-pins.json').read_bytes());del cs['scope']
for m,v in cs.items():
 for p,h in v['parent_objects'].items():
  rel=p.replace('.','/')+'.olean';f=next(x/rel for x in base if (x/rel).is_file());assert hashlib.sha256(f.read_bytes()).hexdigest()==h
 for c in [['lean','-j1','-M6000','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],['lean','-j1','-M6000','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:
  S.run(c,check=True,env=env,cwd=d/'delta')
 assert hashlib.sha256((d/'delta'/(m+'.olean')).read_bytes()).hexdigest()==v['raw_sha256']
