from pathlib import Path as P
import hashlib,json,fcntl,io,tarfile,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
key='U2AtAnyGenuineMarkedSenderAndReceiverTwoFreeCoordinatesAndThreeActualTwoByTwoMinorsExcludeEveryNonzeroProjectivePairOverTheWholeFieldWithoutEnumeratingOneDirectionDec27';core='U2TheLiteralFactorForEveryActualOriginalPostmarkFourteenAt696IsTheSameReceiverQuotientTimesItsSevenDimensionalOriginalOwnerPlaneTimesItsUnchangedSenderKernelCoordinatesDec27';diag=p/'future-ordinary-units'/key;assert 'Invalid argument name `s`'in(diag/'strict.log').read_text() and 'unexpected token' in (diag/'strict.log').read_text()
Q=d/'original696-one-lane-heavy-queue.json'
with (d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=Q.read_bytes();items=json.loads(raw);names=[key,core]
 for _ in range(len(items)):
  for t in items:
   if t['name']not in names and any(n in names for n in t['requires']):names.append(t['name'])
 assert len(names)==16,len(names);mp={n:n+'MatrixTypeR2'for n in names};add=[];rec={}
 for n in names:
  f=s/(n+'.lean');v=f.read_text()
  for a,b in mp.items():v=v.replace('import '+a+'\n','import '+b+'\n')
  v=v.replace('Matrix (Fin 3)(Fin 3)K','Matrix (Fin 3) (Fin 3) K').replace('Matrix (Fin 11)(Fin 4×Fin 3)','Matrix (Fin 11) (Fin 4×Fin 3)').replace("Finset.sum_congr (s:=Finset.univ) rfl (fun j _=>congrArg (fun c:K=>c*v j) (cert i j))","congrArg (fun w:A→K=>∑j:A,w j * v j) (funext (cert i))")
  put(s/(mp[n]+'.lean'),v.encode());t=next(z for z in items if z['name']==n)
  req=[mp.get(r,r)for r in t['requires']];add.append({'name':mp[n],'action':'warm','priority':t['priority']+.001,'requires':req});rec[mp[n]]={'source':h(v.encode()),'prior-preserved':h(f.read_bytes()),'requires':req}
 put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);tmp=Q.with_suffix('.original-certificate-sum-congruence-and-spaced-matrix-type');tmp.write_text(json.dumps(items+add,indent=2)+'\n');tmp.replace(Q)
j=d/'exact-3-pure-quadrics-original-finite-cases-type-correction-and-retained-same-12-source-SHAs.json';put(j,(json.dumps(rec,indent=2)+'\n').encode());data={'source-SHAs.json':j.read_bytes(),'ordinary-diagnostic.log':(diag/'strict.log').read_bytes(),'ordinary-diagnostic.time':(diag/'strict.time').read_bytes(),'generate.py':P(__file__).read_bytes(),'NOTES.txt':b'Two measured Lean frontend errors only: original summation congruence is now by function extensionality, and function arguments in the matrix type are separated. All 12 V24 physical inputs and same open minors retained. Only one pilot before any sibling, independent K not implied by source.\n'}
for n in names:data['sources/'+mp[n]+'.lean']=(s/(mp[n]+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n' for k,v in sorted(data.items())).encode();a=p/'H3-U2-Original-Twelve-Projective-Receiver-Pairs-All-Directions-Three-Quadrics-Physically-Unchanged-After-True-Ordinary-Matrix-Parser-R2-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(data.items()):z=tarfile.TarInfo(k);z.size=len(v);tf.addfile(z,io.BytesIO(v))
g=p/'git-u2-true-three-quadrics-spaced-and-confirmed-sum-R2';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(len(names),len(data),a.stat().st_size,h(a.read_bytes()))
