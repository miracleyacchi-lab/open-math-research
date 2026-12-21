from pathlib import Path
from datetime import datetime,timezone
import hashlib, tarfile, shutil, re
o=Path('h3-publish-2018/G29/Next1160'); h=lambda b:hashlib.sha256(b).hexdigest()
assert all(h((o/path).read_bytes())==key for key,path in (l.split() for l in (o/'GENERATED-SHA256').read_text().splitlines()))
j=(o/'OBSERVED.log').read_text()
stamp=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
payload=o/f'{stamp}-checkpoint'; payload.mkdir()
accept=[]; strict=kern=wait=hold=0.; p1=p2=0
for a in sorted((o/'log').glob('*.accepted')):
 m=a.stem; src=o/'Source'/(m+'.lean'); obj=o/'obj'/(m+'.olean')
 his=h(src.read_bytes()); assert a.read_text()==f'{his} strict22-independent\n'
 z=re.search(rf'^module={m} guard_wait_ms=(\d+)\n{m} strict22-independent {his} guard_held_ms=(\d+)$',j,re.M)
 if not z:continue
 ps=sorted((o/'log').glob(m+'*.SHA256'),key=lambda f:f.stat().st_mtime_ns)
 if not ps:continue
 p=ps[-1]
 files={Path(f):k for k,f in (s.split() for s in p.read_text().splitlines())}
 assert obj.resolve() in files and src.resolve() in files
 assert all(h(f.read_bytes())==k for f,k in files.items())
 metrics=lambda ext:next(f for f in files if f.suffix==ext)
 s=re.fullmatch(r'wall=([0-9.]+) peakKiB=(\d+) exit=0\n',metrics('.strict').read_text())
 k=re.fullmatch(r'wall=([0-9.]+) peakKiB=(\d+) exit=0\n',metrics('.kernel').read_text())
 assert s and k and float(s[1])<=22 and float(k[1])<=17
 strict+=float(s[1]);kern+=float(k[1]);wait+=int(z[1])/1000;hold+=int(z[2])/1000
 p1=max(p1,int(s[2]));p2=max(p2,int(k[2]))
 accept.append((m,his,files[obj.resolve()],s[1],k[1],s[2],k[2],z[1],z[2]))
 for f in [p,a,*files]:
  rel=f.resolve().relative_to(o.resolve())
  to=payload/rel;to.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,to)
for a in ['Source','GENERATED-SHA256','INPUT-SHA256','OBSERVED.log','STATUS.md','WORDS-QUEUE','CHECK-QUEUE','QUEUE','BATCH.json','single.sh','run-all.sh','generate.py','bundle_words.py','fuse_data.py','bundle-checks.py','bundle-terminal.py','restore.py','seal.py','repair-observer.py','split-observer.py','emit-next1160.py','rebundle.py','Failed']:
 f=o/a
 if f.is_dir():shutil.copytree(f,payload/a,dirs_exist_ok=True)
 elif f.exists():shutil.copyfile(f,payload/a)
(p:=payload/'ACCEPTANCE.tsv').write_text('module\tsource_SHA256\tolean_SHA256\tstrict_s\tkernel_s\tstrict_RSS_KiB\tkernel_RSS_KiB\tguard_wait_ms\tguard_hold_ms\n'+''.join('\t'.join(r)+'\n' for r in accept))
final=all(any(x[0]==m for x in accept) for m in ['G29C1160Actual','G29C1160Prefix'])
note=f'Endpoint: {1160 if final else 1128}; verified new modules: {len(accept)}; strict={strict:.3f}s K={kern:.3f}s wait={wait:.3f}s hold={hold:.3f}s RSS={p1}/{p2}KiB. Only receipt-backed strict22 and independent17 modules preserved.\n'
(payload/'REPORT.txt').write_text(note)
(payload/'SHA256SUMS').write_text(''.join(f'{h(f.read_bytes())}  {f.relative_to(payload)}\n' for f in sorted(payload.rglob('*')) if f.is_file()))
arc=payload.with_suffix('.tar.gz')
with tarfile.open(arc,'x:gz') as a:a.add(payload,arcname=payload.name)
(Path(str(arc)+'.sha256')).write_text(h(arc.read_bytes())+'  '+arc.name+'\n')
print(str(arc),h(arc.read_bytes()));print(note)
