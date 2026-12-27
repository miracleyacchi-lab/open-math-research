from pathlib import Path as P
import numpy as np,json,hashlib,tarfile,io,os
d=P(__file__).resolve().parent;p=d.parent;Q=d/'unissued-structural-free-coordinate-alternative';f=next(Q.glob('*OneExactModulusReceipt*Dec27.lean'));R=d/'all-four-real-physical-source-level-certificates'
J=json.loads((R/'manifest.json').read_bytes());H=lambda b:hashlib.sha256(b).hexdigest();owners={}
n=67;mod=1024**n
for o in range(74):
 k='03-owner-native-seven-basis-%02d'%o;raw=R/(k+'.npz');pin=H(raw.read_bytes());assert pin==J['catalog'][k]['sha256']
 with np.load(raw,allow_pickle=False)as t:b=t['res']
 assert b.shape==(67,74);c=[sum(int(v)<<(10*i)for i,v in enumerate(row))%mod for row in b];assert all(y==1024**i for i,y in enumerate(c)),o
 owners[str(o)]={'native03OriginalSHA256':pin,'all67RowPrefixes':True}
ledger={'status':'Original native result inspection only; no Lean execution, no regenerated product and no rank claim','wholeNumberChecks':74*67,'matrixEntriesRepresented':74*67*67,'commonSourceSHA256':H(f.read_bytes()),'allStoredOwners':owners}
data={'source/'+f.name:f.read_bytes(),'compare_fixed_original_inputs.py':P(__file__).read_bytes(),'all-74-row-prefixes.json':(json.dumps(ledger,indent=2)+'\n').encode(),'fixed-parents.txt':b'For original 180 numerical receipts see index b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d. For packed proof source see the 66+36 pinned variants f407f62a4ae2e7d1bdefde583665e9f96af5f3eec215caaae61ce7822f2b0ac2 and df3723cf0dcc856caeb62c63e45ccf0af5ab1ea215dc36d97c6e951873986df8. New source is unissued.\n'}
data['SHA256SUMS']=''.join(H(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode()
n='H3-U2-Only-67-Actual-Integer-Prefixes-For-Each-696-Original-Owner-Pivot-Square-Identical-Physical-Inputs-Source-Not-K-Dec27.tar.xz';a=p/n
if not a.exists():
 with tarfile.open(a,'x:xz')as t:
  for k,v in sorted(data.items()):
   z=tarfile.TarInfo(k);z.size=len(v);t.addfile(z,io.BytesIO(v))
with tarfile.open(a)as t:assert all(t.extractfile(k).read()==v for k,v in data.items())
g=p/'git-native696-all-74-separate-original-67-integer-prefixes-source-only';g.mkdir(exist_ok=True)
for k,v in data.items():
 h=g/k;h.parent.mkdir(exist_ok=True,parents=True)
 if h.exists():assert h.read_bytes()==v
 else:h.write_bytes(v)
if not(g/n).exists():os.link(a,g/n)
print(a.stat().st_size,len(data),H(a.read_bytes()),'row receipts',ledger['wholeNumberChecks'],'replaces syntactically distinct pivot cell assertions',ledger['matrixEntriesRepresented'])
