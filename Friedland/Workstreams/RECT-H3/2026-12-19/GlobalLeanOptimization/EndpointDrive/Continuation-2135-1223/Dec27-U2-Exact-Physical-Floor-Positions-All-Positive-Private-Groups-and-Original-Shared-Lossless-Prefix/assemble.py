from pathlib import Path as P
import hashlib,fcntl,json,tarfile,io,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,v):
 if f.is_file():assert f.read_bytes()==v,f
 else:f.write_bytes(v)
chron='U2TheTrueChronologicalOrderOfAllPrivateAndSharedRowsAtAnyUnroundedSenderDensityPaysEveryPrefixAndBuildsTheOriginalFloorSupportedBaseAndExtraCoefficientTableAtEveryPositivePrivateCountDec27';hetero='U2EveryReallySurvivingPrivateSenderHasACommonPrefixSupportedOriginalCoefficientArrayAtItsTrueNonuniformMarkedSpacesWithoutIdentifyingDistinctOwnerPlanesOrQuotientsDec27'
chain=[next(s.glob(pat)).stem for pat in ['U2AnActualTriangularOriginalGaleSender*Dec27.lean','U2AllActualNativeMixedSendersFitOneFloor*Dec27.lean','U2TheActualSharedMixedSenderCoefficientArrayHasOnePrefixSupported*Dec27.lean']]+[chron,hetero]
ps=list(dict.fromkeys([s,p/'actual-clipped-14319',p/'true-twelve-originals',p/'cold-joint',*map(P,(p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':'))]));records={};adds=[]
for idx,n in enumerate(chain):
 f=s/(n+'.lean');txt=f.read_text();deps=[line[7:]for line in txt.splitlines()if line.startswith('import ')];old={};parents=[]
 for m in deps:
  if m in chain:parents.append(m);continue
  rel=m.replace('.','/')+'.olean';obj=next(q/rel for q in ps if(q/rel).is_file());old[m]=h(obj.read_bytes())
 records[n]={'src':h(f.read_bytes()),'needs-new':parents,'fixed-parent-SHAs':old}
 adds.append(dict(name=n,action='warm',priority=[15.2,15.25,15.3,12.25,15.35][idx],requires=parents))
f=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);qr=f.read_bytes();items=json.loads(qr);assert not{z['name']for z in items}&set(chain)
 put(d/'immutable-queue-snapshots'/(h(qr)+'.json'),qr);t=f.with_suffix('.all-true-dedicated-rows-and-source-only');t.write_text(json.dumps(items+adds,indent=2)+'\n');t.replace(f)
def witness(a,b,c,m,p,s,t,x,y):
 r=(a*b*c+a+b+c-3)//(a+b+c-2);k=x*(p+1)+y
 sh=lambda i:((i+1)*y+x-1)//x;rows=[i*(p+1)+p+sh(i)for i in range(x)]
 pr=[list(range(row-p,row))for row in rows];shared=[row for row in range(k)if not any(row in arr for arr in pr)and row not in rows];assert k+c==r and r==k*m+x and all(x*row//k==i and(i+1)*t<=sh(i)*s and len([j for j in shared if j<row])==sh(i) for i,row in enumerate(rows))
 return {'a,b,c,r':[a,b,c,r],'m,p,s,postprivate_t,x,y,k':[m,p,s,t,x,y,k],'sender_rows':rows,'dedicated_rows':pr,'ordered_shared_rows':shared,'classification':'arithmetic original row positions only. No claimed original polar rank/validity or actual residual membership.'}
examples=[witness(5,13,29,3,2,2,1,3,4),witness(14,55,630,10,0,4,3,36,30)]
j=d/'all-physical-6118-positive-private-ferrers-timetable-source-record-and-two-scope-examples-not-kernel.json'
put(j,(json.dumps({'modules':records,'example-original-support-only':examples},indent=2)+'\n').encode())
data={'manifest-and-two-illustrations.json':j.read_bytes(),'assemble.py':P(__file__).read_bytes(),'NOTES.txt':b"Sources and fixed external parent SHAs only. Private p can be positive; the row of sender i is i(p+1)+p+ceil((i+1)y/x), after p own slots and the specified shared prefix. Formula floor(x*row/k)=i on the same physical base and extra coordinates. The final proof varies neither the actual postprivate Z_i nor the actual receiver D_j to quantize a direction. The needed remaining geometry is for the same markings at (13) and actual (14), not proven by this archive. This does not assert an original full #133/GaleDirect or true U2 nonhit. V24 SHA786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7.\n"}
for n in chain:data['source/'+n+'.lean']=(s/(n+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(b)+'  '+k+'\n'for k,b in sorted(data.items())).encode();a=p/'H3-U2-Unrounded-Positive-Private-6118-True-Shared-Prefix-Timetable-Original-Floor-Coefficients-and-Physical-Heterogeneous-Quotient-Pencil-Source-Only-Dec27.tar.xz'
if not a.exists():
 with tarfile.open(a,'x:xz')as tf:
  for k,b in sorted(data.items()):i=tarfile.TarInfo(k);i.size=len(b);tf.addfile(i,io.BytesIO(b))
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==b for k,b in data.items())
g=p/'git-actual-positive-private-ferrers-receiver-clock-and-same-real-senders';g.mkdir(exist_ok=True)
for k,b in data.items():
 f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,b)
if not(g/a.name).exists():os.link(a,g/a.name)
print(len(data),a.stat().st_size,h(a.read_bytes()))
