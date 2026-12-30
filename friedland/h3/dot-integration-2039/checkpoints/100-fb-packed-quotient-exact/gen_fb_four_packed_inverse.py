#!/usr/bin/env python3
"""Source-only exact packed verification variant for existing four marked→marked pairs.
Uses the frozen inverse ledger, no rank search, no accepted recomputation.
New module names; original namespace definitions match their pair consumers.
"""
from pathlib import Path
import hashlib,json
import numpy as np
R=Path(__file__).resolve().parent
old=R/'gen_fb_all_pairs_v2.py';assert hashlib.sha256(old.read_bytes()).hexdigest()=='a2856a4549cdbc994863b99b6ab87e17707b08b3aa216bac6f6364b8b0497072'
# definitions only, do not execute its generation/ledger rewrite.
s=old.read_text();q=s[:s.index('for z in map(int,sys.argv[1:]):generate(z)')];env={'__file__':str(old)};exec(q,env)
Gen=env['Gen'];read=env['all_inverse_inputs'];pack=env['pack'];P=1009;BM=1<<30;Q0=1<<20;A0=1<<10
ledger=R/'FBInverseDedupV2Ledger.json';assert hashlib.sha256(ledger.read_bytes()).hexdigest()=='d1b9df0740ca48704fdd0ab4f81b7afc897973eb0ec4c08d75a8a3b54cf0868d'
rows=[x for x in json.loads(ledger.read_text()) if x['pair'] in [0,1,8,9]]
assert len(rows)==16;assert len(set(x['provider'] for x in rows))==10
mapping={};out=[]
for x in rows:
 A,C=read(x['pair'])[x['usage'][-1]];A=A.astype(np.int64);C=C.astype(np.int64);n=x['n'];assert A.shape==C.shape==(n,n)
 hh=hashlib.sha256(A.astype('<i2').tobytes()+C.astype('<i2').tobytes()).hexdigest();assert hh==x['byte_sha256']
 if x['provider'] in mapping:continue
 D=A@C;I=np.eye(n,dtype=np.int64);assert np.array_equal(D%P,I);Q=(D-I)//P;assert np.min(Q)>=0 and np.max(Q)<Q0 and np.max(A)<A0 and np.max(C)<A0;assert n*(A0-1)**2<BM and P*(Q0-1)+1<BM
 mod='FBInvPacked'+hh[:20];ns=x['namespace'];g=Gen(-1)
 g.add(f'''import FBPackedInverseRowsV2
open Matrix
open scoped BigOperators
namespace {ns}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
abbrev K := ZMod 1009''')
 for name,arr,width in [('ARow',A,10),('CRow',C,10),('QRow',Q,20),('PC',C,30),('PQ',Q,30)]:g.vec(name,[pack(row,width) for row in arr])
 g.add(f'def IA (i j:Fin {n}):Nat := radixDigit {A0} (ARow i) j')
 g.add(f'def IInv:Matrix (Fin {n}) (Fin {n}) K := natZMatrix 1009 (fun i j=>radixDigit {A0} (CRow i) j)')
 g.forall('spreadC',n,None,lambda i,j:f'PC {i}=spreadDigits {A0} {BM} {n} (CRow {i})',8 if n>100 else None)
 g.forall('spreadQ',n,None,lambda i,j:f'PQ {i}=spreadDigits {Q0} {BM} {n} (QRow {i})',8 if n>100 else None)
 g.forall('dotTest',n,None,lambda i,j:f'packedRowDot {A0} {n} (ARow {i}) PC = 1009*PQ {i}+{BM}^{i}.val',2 if n>100 else None)
 g.add(f'''theorem Iinverse : natZMatrix 1009 IA * IInv=1 :=
  compact_fixed_inverse_rows (p:=1009) {BM} {A0} {A0} {Q0} ARow CRow QRow PC PQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) spreadC spreadQ dotTest
#print axioms Iinverse
end {ns}''')
 txt=''.join(g.s);target=R/(mod+'.lean');assert not target.exists();target.write_text(txt)
 (R/(mod+'Type.lean')).write_text(f'import {mod}\n#check @{ns}.Iinverse\n#print axioms {ns}.Iinverse\n')
 mapping[x['provider']]=mod;out.append({'old':x['provider'],'new':mod,'ns':ns,'n':n,'matrix_sha':hh,'source_sha':hashlib.sha256(txt.encode()).hexdigest(),'bytes':len(txt),'max_Q':int(Q.max())})
# Adapt only import lines of the four pair-stage Pivots/MRef modules
manifest=json.loads((R/'FB-AllPairs-V2-StageManifest.json').read_text());adapt=[]
for x in manifest:
 if x['module'][:12] not in ['FBCertPair00','FBCertPair01','FBCertPair08','FBCertPair09']:continue
 f=R/(x['module']+'.lean');s=f.read_text();assert hashlib.sha256(s.encode()).hexdigest()==x['sha256']
 t=s
 # Rename every stage import and module path, preserve theorem body namespace
 for m in mapping:t=t.replace('import '+m+'\n','import '+mapping[m]+'\n')
 for z in [0,1,8,9]:
  pref=f'FBCertPair{z:02}V2';t=t.replace('import '+pref,'import '+pref+'Packed')
 dest=R/(x['module'].replace('V2','V2Packed',1)+'.lean');assert not dest.exists();dest.write_text(t)
 adapt.append({'old':x['module'],'new':dest.stem,'source_sha':hashlib.sha256(t.encode()).hexdigest(),'bytes':len(t)})
(R/'FB-FourPackedInverse-SourceOnly-Ledger.json').write_text(json.dumps({'inverse':out,'stages':adapt},indent=2)+'\n')
print('10 exact fixed inverse sources',len(out),'bytes',sum(x['bytes'] for x in out));print('adapted stages',len(adapt),'bytes',sum(x['bytes'] for x in adapt));print('ledger SHA',hashlib.sha256((R/'FB-FourPackedInverse-SourceOnly-Ledger.json').read_bytes()).hexdigest())
