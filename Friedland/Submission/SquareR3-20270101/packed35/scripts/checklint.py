import json,subprocess,pathlib,hashlib,re
for p in sorted(pathlib.Path('proofs').glob('*')):
 b=p.read_bytes()
 k=re.search(rb'verified_(\d+_\d+)\s*$',b)[1].decode()
 t=pathlib.Path('/tmp/split35/ver'+k+'.json')
 if t.exists() and json.load(t.open())['sha']==hashlib.sha256(b).hexdigest():continue
 d=json.loads(subprocess.check_output(['python','tools/lint.py',str(p),'data/catalog.json']))
 print(k,len(b),d['ok'],d['errors'][:2],flush=True)
 t.write_text(json.dumps(dict(sha=hashlib.sha256(b).hexdigest(),path=str(p),size=len(b),ok=d['ok'],errors=d['errors'])))
