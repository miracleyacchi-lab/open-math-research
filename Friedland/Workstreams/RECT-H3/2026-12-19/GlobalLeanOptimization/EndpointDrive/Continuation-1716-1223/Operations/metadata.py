from pathlib import Path
import concurrent.futures, subprocess, hashlib, json, re, csv
R=Path('h3-migration-1716'); P='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
BASE='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/3a4d84c75f8e945eac5ae8aceb9b815e18592399/'
paths=Path('h3-recovery-1630/all-paths.txt').read_text().splitlines()
def get(path,target):
 if not target.exists():
  target.parent.mkdir(parents=True,exist_ok=True)
  tmp=target.with_name(target.name+'.tmp')
  subprocess.run(['curl','-fLsS','--retry','1','--max-time','45',BASE+path,'-o',str(tmp)],check=True,stdout=subprocess.DEVNULL)
  tmp.rename(target)
 return target.read_bytes()
# Targeted custody and replay archives plus metadata, not all sealed binaries.
wanted=[p for p in paths if p.startswith(P) and re.search(r'/(CHECKPOINTS\.tsv|ACCEPTANCE\.tsv|METRICS\.tsv|[^/]*MEMBERS[^/]*\.sha256|[^/]*SEALED[^/]*\.sha256|[^/]*ARCHIVE[^/]*\.tsv|[^/]*RESTORE[^/]*\.tsv|[^/]*ALLOC-PINS[^/]*\.tsv|[^/]*EXACT-ALLOC[^/]*\.tsv)$',p)]
extra=['Continuation-1818/OfficialReplay/FINAL-ROOT-EMPTY-SELECTION.tar.gz.parts.sha256','Continuation-1702/OfficialReplay/FINAL-CLOSURE-CUSTODY.tar.gz.parts.sha256']
def meta(p):
 try:
  b=get(p,R/'Metadata'/p.removeprefix(P));return (p,str(len(b)),hashlib.sha256(b).hexdigest(),'remote-read')
 except Exception as e:return(p,'0','',str(e))
def archive(rel):
 p=P+rel; manifest=get(p,R/'Archives'/rel); base=rel.rsplit('/',1)[0]; dest=R/'Archives'/rel.removesuffix('.parts.sha256')
 data=b''
 for line in manifest.decode().splitlines():
  h,n=line.split(maxsplit=1); n=Path(n).name
  b=get(P+base+'/'+n,dest.parent/n);assert hashlib.sha256(b).hexdigest()==h,(n,h)
  data+=b
 dest.write_bytes(data)
 print('CUSTODY',dest,len(data),flush=True)
with concurrent.futures.ThreadPoolExecutor(10) as ex:
 tasks=[ex.submit(archive,x) for x in extra]
 rows=list(ex.map(meta,wanted))
 for t in tasks:
  try:t.result()
  except Exception as e:print('archive failed',e,flush=True)
(R/'METADATA-REMOTE.tsv').write_text('path\tbytes\tsha256\tstatus\n'+'\n'.join('\t'.join(x) for x in rows)+'\n')
print('METADATA',len(rows),'ok',sum(x[-1]=='remote-read' for x in rows),flush=True)
