from pathlib import Path as P
import tarfile,hashlib,json,sys,subprocess as S,os,time,re
p=P(__file__).resolve().parent;archive=sys.argv[1];go='--run' in sys.argv;assert archive.endswith('.tar.xz') and '/'not in archive
v=p/'remote-cold'/archive;local=p/archive;sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();assert v.read_bytes()==local.read_bytes()
for f in(v,local):os.setxattr(f,'user.library-file-version',b'0')
d=p/'separate-unit-readbacks'/sha(v)[:12];d.mkdir(exist_ok=True,parents=True)
with tarfile.open(v)as tar:
 for line in tar.extractfile('SHA256SUMS').read().decode().splitlines():
  h,n=line.split('  ',1);data=tar.extractfile(n).read();assert hashlib.sha256(data).hexdigest()==h,n
  dst=d/n;assert dst.resolve().is_relative_to(d.resolve());dst.parent.mkdir(exist_ok=True,parents=True)
  if dst.is_file():assert dst.read_bytes()==data,dst
  else:dst.write_bytes(data)
 print('actual_remote',v.name,v.stat().st_size,len(tar.getnames()),sha(v),flush=True)
if not go:sys.exit()
doc=json.loads((d/'input-and-raw-pins.json').read_bytes());del doc['scope']
for m,spec in doc.items():
 if (p/'hold-new-U2-checks-until-U5-U4').is_file():print('priority hold: next cold not started');sys.exit(75)
 spec0=json.loads((p/'future-ordinary-units'/m/'source-inputs.json').read_bytes())
 target=d/'rebuild'/m;target.mkdir(exist_ok=True,parents=True)
 for suffix in ['.lean','.audit.lean']:
  f=d/'delta'/(m+suffix);dst=target/f.name
  if dst.is_file():assert dst.read_bytes()==f.read_bytes()
  else:dst.write_bytes(f.read_bytes())
 parents=dict(spec['parent_objects']);front=[str(d/'rebuild'/q) for q in doc if (d/'rebuild'/q/'K.time').is_file() and (d/'rebuild'/q/'K.time').read_text().endswith('exit=0')]
 spec0['expected_raw_sha256']=spec['raw_sha256'];spec0['physical_path']=':'.join(front+[spec0['physical_path']]);assert spec0['parent_objects']==parents
 n=target/'source-inputs.json';n.write_text(json.dumps(spec0,sort_keys=True)+'\n')
 ret=S.run([sys.executable,str(p/'single-fifo-ticket-future-ordinary-official-root-checks.py'),str(n)]).returncode
 if ret:sys.exit(ret)
 print(m,'exact_cold',sha(target/(m+'.olean')),flush=True)
