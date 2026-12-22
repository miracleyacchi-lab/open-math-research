from pathlib import Path
import hashlib,json,re,shutil,os
r=Path.cwd(); s=r/'h3-root-1352/spine';q=r/'h3-dispatch-1352/inbox'
names='''SharedSpinePhysicalScalarSplit SharedSpinePhysicalRadialRoster SharedSpinePhysicalScalarBasis SharedSpineScalarJointCutoff SharedSpineFirstScalarCoreRosterShear SharedSpineFullMultibatchPencil SharedSpineFixedPActualPencil SharedSpineFixedPLiteralDirectness SharedSpineFixedPCoordinateReadback SharedSpineFixedPDirectnessReindex SharedSpineFixedPNormalizedSection SharedSpineFixedPSectionGuard SharedSpineFirstBatchChangedEntire SharedSpineSchubertScalarReserveFixedChart SharedSpineSchubertNormalAffineMatrix SharedSpineActualCharge'''.split()
pinfile=r/'h3-p38-recovery-0412/legacy-basis/1920/Archives/Endpoints-1920.tar/Endpoints/Replay/KERNEL-SELECTED-OBJECTS.tsv'
pins={v[0]:v[-1] for l in pinfile.read_text().splitlines() if len(v:=l.split('\t'))==3}
srcIndex={}
for l in (r/'h3-lane1-0857/source-dag-retry.tsv').read_text().splitlines():
 v=l.split('\t')
 if len(v)==5 and bool(re.fullmatch(r'[0-9a-f]{40}',v[1])):srcIndex[v[0]]=v
rootbase=json.loads((q/'spine-SharedSpinePhysicalScalarCore-1352.json').read_text())
lp=rootbase['lean_path']; dirs=[Path(p) for p in lp.split(':')]
found={}
for root in (r/'h3-lane1-0857/Verified',r/'h3-lane1-0922/Verified',r/'h3-lane1-0922/base-selected',r/'h3-cold-snapshot-1140',r/'h3-spine-1207/Verified'):
 for m in names:
  p=root/(m+'.olean')
  if p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==pins.get(m):
   found.setdefault(m,p)
for m in names:
 if m in found:
  shutil.copyfile(found[m],s/(m+'.olean'));print(m,'historical-pin-reused',pins[m],sep='\t');continue
 p=r/f'h3-lane1-0857/sources/{m}/{m}.lean'
 if not p.is_file() or m not in srcIndex:print(m,'no exact-source evidence',sep='\t');continue
 b=p.read_bytes(); sh=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(); assert sh==srcIndex[m][1],m
 source=b.decode(); ns=set(re.findall(r'^namespace\s+([\w.]+)\s*$',source,re.M)); decls=re.findall(r'^#print axioms\s+([\w.]+)\s*$',source,re.M)
 if len(ns)!=1 or not decls:
  print(m,'manual declaration audit',ns,decls,sep='\t');continue
 if (s/f'{m}.olean').is_file():continue
 dep=re.findall(r'^(?:public )?import\s+(SharedSpine\w+|ThirdReduced\w+)\s*$',source,re.M)
 deps=[]; blocked=[]
 for n in dep:
  if n in found or any((t/f'{n}.olean').exists() for t in dirs):continue
  if n in names or any(q.glob(f'spine-{n}-*.json')):deps.append(n)
  else:blocked.append(n)
 if blocked:print(m,'blocked',';'.join(blocked),sep='\t');continue
 (s/f'{m}.lean').write_bytes(b); n=next(iter(ns))
 (s/f'{m}.audit-decls').write_text(''.join(f'{n}.{z}\n' if not z.startswith(n+'.') else z+'\n' for z in decls))
 t=dict(rootbase,module=m,deps=deps,source_sha256=hashlib.sha256(b).hexdigest(),priority=-88)
 f=q/f'spine-{m}-1352.json';tmp=f.with_suffix('.new');tmp.write_text(json.dumps(t));tmp.replace(f)
 print(m,'queued',sh,','.join(deps),sep='\t')
