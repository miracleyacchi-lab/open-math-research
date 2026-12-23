from pathlib import Path
import csv, hashlib, tarfile, subprocess, concurrent.futures
R=Path('h3-recovery-1630')
P='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/3a4d84c75f8e945eac5ae8aceb9b815e18592399/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
names='EvenDivisorPaperPhysical1302 EvenDivisorTwoConditions1302 FourIntervalArithmetic1338 FourIntervalCoefficients1338 FourIntervalCarryActual1338 FourCyclicSchedule1338 PaperCycleFullInterpolation1338 FourOrdinaryPaperBasis1405 EvenDivisorLineBudget1405 EvenDivisorCommonLine1405 FourMarkedFrameCore1405 FourV24PhysicalMark1442 EvenDivisorNormalPrefix1442'.split()
def sha(b):return hashlib.sha256(b).hexdigest()
def get(url,p):
 if not p.exists():
  p.parent.mkdir(exist_ok=True,parents=True)
  tmp=p.with_name(p.name+'.tmp')
  subprocess.run(['curl','-fLsS','--retry','2','--max-time','60',url,'-o',str(tmp)],check=True)
  tmp.rename(p)
 return p.read_bytes()
A={}
for n in names:
 st=n[-4:]
 row=next(x for x in csv.DictReader((R/f'ACCEPTANCE-{st}.tsv').open(),delimiter='\t') if x.get('module')==n)
 A.setdefault((st,row['archive']),[]).append((n,row))
def restore(kv):
 (st,arc), rows=kv
 url=P+f'Continuation-{st}-1223/'+arc.rsplit('/',1)[0]+'/'
 dest=R/'F-archives'/st/Path(arc).name
 prefix=dest.name.removesuffix('.tar.gz')
 manifest=get(url+prefix+'.parts.sha256',dest.parent/(prefix+'.parts.sha256'))
 data=b''
 for line in manifest.decode().splitlines():
  h,n=line.split(maxsplit=1); n=Path(n).name; b=get(url+n,dest.parent/n)
  assert sha(b)==h,(n,h)
  data+=b
 if dest.exists(): assert dest.read_bytes()==data
 else: dest.write_bytes(data)
 results=[]
 with tarfile.open(dest) as t:
  for n,row in rows:
   for ext,col in [('lean','source_sha256'),('olean','object_sha256')]:
    member=next(m for m in t.getmembers() if m.isfile() and Path(m.name).name==n+'.'+ext)
    content=t.extractfile(member).read(); h=sha(content)
    assert h==row[col],(n,ext,h,row[col])
    target=R/'objects'/f'{n}.{ext}'
    existed=target.exists()
    if existed: assert sha(target.read_bytes())==h
    else: target.write_bytes(content)
    results.append((n,ext,h,str(target),f'Continuation-{st}-1223/'+arc,'already exact' if existed else 'restored exact'))
 return results
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 rows=sum(ex.map(restore,A.items()),[])
out=R/'F-source-recovery-1706.tsv'
out.write_text('module\text\tsha256\tlocal_path\tarchive\tstatus\n'+'\n'.join('\t'.join(x) for x in rows)+'\n')
print(out, len(rows), sum(x[-1]=='restored exact' for x in rows))
