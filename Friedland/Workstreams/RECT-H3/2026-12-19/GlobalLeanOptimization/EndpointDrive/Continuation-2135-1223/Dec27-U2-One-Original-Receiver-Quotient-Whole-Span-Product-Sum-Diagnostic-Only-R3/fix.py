from pathlib import Path as P
import hashlib,json,fcntl,io,tarfile,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
key=next(s.glob('*NoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2.lean')).stem
diag=p/'future-ordinary-units'/key;assert 'Invalid rewrite argument' in (diag/'strict.log').read_text()
Q=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=Q.read_bytes();its=json.loads(raw);names=[key]
 for _ in range(len(its)):
  for t in its:
   if t['name']not in names and any(z in names for z in t['requires'])and 'DeferredUnusedAdditionalPairUntilUnsuccessfulGenuineProjectiveOrbitConsumer'not in t['requires']:names.append(t['name'])
 assert len(names)==3,names;mp={n:n+'DotR3'for n in names};new=[];rec={}
 for n in names:
  f=s/(n+'.lean');v=f.read_text()
  for a,b in mp.items():v=v.replace('import '+a+'\n','import '+b+'\n')
  if n==key:
   assert 'rw [g,Finset.mul_sum]'in v;v=v.replace('rw [g,Finset.mul_sum]','change (∑b:B,F i (a,b)*(y a*z b))=y a*(∑b:B,F i (a,b)*z b)\n   rw [Finset.mul_sum]')
  put(s/(mp[n]+'.lean'),v.encode());r=next(z for z in its if z['name']==n);req=[mp.get(a,a)for a in r['requires']];new.append({'name':mp[n],'action':'warm','priority':r['priority']+.0005,'requires':req});rec[mp[n]]=[h(v.encode()),h(f.read_bytes()),req]
 put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);t=Q.with_suffix('.true-dot-physical-scope');t.write_text(json.dumps(its+new,indent=2)+'\n');t.replace(Q)
data={'source-SHAs.json':(json.dumps(rec,indent=2)+'\n').encode(),'ordinary-diagnostic.log':(diag/'strict.log').read_bytes(),'ordinary-diagnostic.time':(diag/'strict.time').read_bytes(),'fix.py':P(__file__).read_bytes(),'NOTES.txt':b'Only one equation changed after ordinary elaboration: use the explicit Finite product type and original row-column dot product, instead of attempting to rewrite by a locally evaluated scalar. Arbitrary-field three-quadrics soundness is already raw b699390a; not rerun. Only genuine pilot S1R0 retained; no duplicate eleven siblings. No new acceptance in this archive.'}
for n in names:data['sources/'+mp[n]+'.lean']=(s/(mp[n]+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(b)+'  '+k+'\n'for k,b in sorted(data.items())).encode();a=p/'H3-U2-Original-All-Direction-Receiver-Span-Actual-Product-Coefficients-After-One-Ordinary-Local-Dot-Product-Diagnostic-Pilot-Only-R3-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,b in sorted(data.items()):i=tarfile.TarInfo(k);i.size=len(b);tf.addfile(i,io.BytesIO(b))
g=p/'git-u2-original-actual-only-one-pivot-DotR3';g.mkdir(exist_ok=True)
for k,b in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,b)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==b for k,b in data.items())
print(len(data),a.stat().st_size,h(a.read_bytes()))
