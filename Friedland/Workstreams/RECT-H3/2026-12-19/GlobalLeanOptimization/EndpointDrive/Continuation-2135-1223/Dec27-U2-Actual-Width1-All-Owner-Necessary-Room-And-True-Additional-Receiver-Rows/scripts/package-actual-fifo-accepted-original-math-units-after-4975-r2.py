from pathlib import Path as P
import hashlib,tarfile,io,json,sys,os,re
p=P(__file__).resolve().parent;b=p.parent/'restored-h3-1227'
h=lambda v:hashlib.sha256(v).hexdigest()
key=sys.argv[1];assert re.fullmatch('[A-Za-z0-9-]+',key)
mods=sys.argv[2:];assert mods
members={};records={}
for m in mods:
 d=p/'future-ordinary-units'/m;v=json.loads((d/'source-inputs.json').read_bytes());assert v['module']==m
 dist=[P(x)for x in v['physical_path'].split(':')]
 pins={}
 for module,sha in v['parent_objects'].items():
  rel=module.replace('.','/')+'.olean';f=next(q/rel for q in dist if (q/rel).is_file());assert h(f.read_bytes())==sha
  pins[module]=sha
 for x in (m+'.lean',m+'.olean',m+'.audit.lean'):
  members['delta/'+x]=(d/x).read_bytes()
 for phase in ['strict','audit','K']:
  t=d/(phase+'.time');assert t.is_file() and t.read_text().strip().endswith('exit=0'),(m,phase)
  for ext in ['time','log']:members['evidence/'+m+'/'+phase+'.'+ext]=(d/(phase+'.'+ext)).read_bytes()
 records[m]={k:v[k]for k in ('terms','source_sha256','audit_sha256','parent_objects')};records[m]['raw_sha256']=h((d/(m+'.olean')).read_bytes())
records['scope']='各定理の正確な型をverified-typesに限って受理。全域H3・九入力・新cutは不変。Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。旧復旧476/476を再計算しない。'
members['input-and-raw-pins.json']=(json.dumps(records,indent=2,ensure_ascii=False)+'\n').encode()
for f in [P(__file__),p/'single-fifo-ticket-future-ordinary-official-root-checks.py',p/'one-ordinary-math-unit-without-duplicate-work-on-original-twelve-and-all-true-physical-banks-after-official-cold.py']:members['scripts/'+f.name]=f.read_bytes()
members['replay-differential.py']=b'''from pathlib import Path as P
import os,json,hashlib,subprocess as S,re
d=P(__file__).resolve().parent;env={**os.environ,'LEAN_PATH':str(d/'delta')+':'+os.environ['LEAN_PATH']};base=[P(z)for z in env['LEAN_PATH'].split(':')]
cs=json.loads((d/'input-and-raw-pins.json').read_bytes());del cs['scope']
for m,v in cs.items():
 for p,h in v['parent_objects'].items():
  rel=p.replace('.','/')+'.olean';f=next(x/rel for x in base if (x/rel).is_file());assert hashlib.sha256(f.read_bytes()).hexdigest()==h
 for c in [['lean','-j1','-M6000','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],['lean','-j1','-M6000','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:
  S.run(c,check=True,env=env,cwd=d/'delta')
 assert hashlib.sha256((d/'delta'/(m+'.olean')).read_bytes()).hexdigest()==v['raw_sha256']
'''
refs=p.parent/'h3-recovery-1227/u5-port-join/source38/PaperPackage38/references/Friedland-V24.tex';members['input/V24-SHA256.txt']=(h(refs.read_bytes())+'\n').encode()
members['README.ja.txt']='新規の空ディレクトリで展開しSHA256SUMSを照合。統一manifestとBank89、selected物理親のpinを用意し、固定runtimeをPATH、正本.oleanのディレクトリをLEAN_PATHに設定。replay-differential.pyが各親SHA照合、元源から同一raw再構成、型/公理表示、独立カーネルによる検証を逐次行う。完全offline総展開ではない。型で必要とされる条件を取り除いたと解釈しない。'.encode()
members['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(members.items())).encode()
out=p/('H3-U2-Independent-K-Verified-Genuine-'+key+'-after-Certified-4975-Dec27.tar.xz')
if not out.exists():
 with tarfile.open(out,'x:xz')as tar:
  for n,v in sorted(members.items()):
   ti=tarfile.TarInfo(n);ti.size=len(v);tar.addfile(ti,io.BytesIO(v))
with tarfile.open(out)as tar:assert len(tar.getnames())==len(members) and all(tar.extractfile(n).read()==v for n,v in members.items())
print(out.name,out.stat().st_size,len(members),h(out.read_bytes()),flush=True)
