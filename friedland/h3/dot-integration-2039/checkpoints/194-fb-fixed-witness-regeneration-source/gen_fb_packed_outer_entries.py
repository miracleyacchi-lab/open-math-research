#!/usr/bin/env python3
"""Regenerate ONLY compressed entry-equality proof sources for frozen pairs
0/1/8/9. No matrix Gaussian elimination, no new witness, no rank search.
Read already frozen exact JV/FW projected digit tables and original M0.
Requires accepted FBPackedKroneckerRows soundness before Lean replay.
Run with explicit pair IDs; no accepted pair02/04 is touched.
"""
from pathlib import Path
import hashlib,json,re,sys
import numpy as np
W=Path(__file__).resolve().parent
old=W/'gen_fb_all_pairs_v2.py';assert hashlib.sha256(old.read_bytes()).hexdigest()=='a2856a4549cdbc994863b99b6ab87e17707b08b3aa216bac6f6364b8b0497072'
base=W/'FB-FourPackedInverse-SourceOnly-Ledger.json';assert hashlib.sha256(base.read_bytes()).hexdigest()=='fcb5fb57fa134b7fca0122d01cd8f0d5ed66f95e8804a993cd37d56c793e6e18'
x=json.loads(base.read_text());records={v['new']:v for v in x['stages']};providers={i['new']:i for i in x['inverse']}
s=old.read_text();env={'__file__':str(old)};exec(s[:s.index('for z in map(int,sys.argv[1:]):generate(z)')],env)
Gen=env['Gen'];pack=env['pack'];data=env['data'];ledger=env['ledger'];P=1009;B=1<<21;A0=1<<10
assert len(sys.argv)>1,'explicit frozen pair IDs required'
ids=list(map(int,sys.argv[1:]));assert len(set(ids))==len(ids) and set(ids)<=set((0,1,8,9))
def read(name):
 p=W/(name+'.lean');z=p.read_bytes();assert hashlib.sha256(z).hexdigest()==records[name]['source_sha'];return z.decode()
def arr(text,base,n,m):
 q=re.search(r'def '+base+r'Data : Array Nat := #\[([^\]]+)\]',text);assert q
 a=[int(t,0) for t in q.group(1).split(',')];assert len(a)==n
 out=np.asarray([[(v>>(10*j))&(A0-1) for j in range(m)] for v in a],dtype=np.int64)
 assert all(v<(A0**m) for v in a);return out
out=[]
for z in ids:
 spec=ledger[z];d=spec['d'];g=spec['receiver'][1];n=d*g;assert spec['columns']==n
 pref=f'FBCertPair{z:02}V2Packed';ns=f'RectangularH3.FBOriginalV24.FBCertPair{z:02}V2'
 JV=arr(read(pref+'ProjV'),'JV',d,n);FW=arr(read(pref+'ProjW'),'FW',g,n)
 M=data[f'{z:02d}_M0'].astype(np.int64);C=data[f'{z:02d}_Minv'].astype(np.int64);assert M.shape==C.shape==(n,n)
 hh=hashlib.sha256(M.astype('<i2').tobytes()+C.astype('<i2').tobytes()).hexdigest();prov='FBInvPacked'+hh[:20];assert providers[prov]['matrix_sha']==hh;fn=providers[prov]['ns']
 # Actual original matrix entry formula: same row i of the SAME frozen
 # JV and FW, no recalculation of either projection or any inverse.
 D=(JV.T[:,:,None]*FW.T[:,None,:]).reshape(n,n);assert np.array_equal(D%P,M)
 Q=(D-M)//P;assert Q.min()>=0 and Q.max()<A0 and (A0-1)**2<B and A0-1+P*(A0-1)<B
 q=Gen(z);q.add(f'''import {pref}MRef
import FBPackedKroneckerRows
open Matrix
open scoped BigOperators
namespace {ns}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩''')
 for nm,A in [('OuterUR',JV.T),('OuterVR',FW.T),('OuterQR',Q)]:q.vec(nm,[pack(row,10) for row in A])
 q.forall('outerURRead',n,d,lambda i,j:f'radixDigit {A0} (OuterUR {i}) {j}=JV {j} {i}',32)
 q.forall('outerVRRead',n,g,lambda i,j:f'radixDigit {A0} (OuterVR {i}) {j}=FW {j} {i}',32)
 q.forall('outerPackedTest',n,None,lambda i,j:f'spreadDigits {A0} ({B}^{g}) {d} (OuterUR {i})*spreadDigits {A0} {B} {g} (OuterVR {i}) = spreadDigits {A0} {B} {n} ({fn}.ARow {i})+1009*spreadDigits {A0} {B} {n} (OuterQR {i})',8)
 q.add(f'''def idxD (j : Fin {n}) : Fin {d} := ⟨j.val/{g}, by omega⟩
def idxG (j : Fin {n}) : Fin {g} := ⟨j.val%{g}, by omega⟩
theorem entryNatDirectMod (i j:Fin {n}):
    (JV (idxD j) i * FW (idxG j) i)%1009=IMA i j%1009 := by
  have h:=compact_outer_row_mod {B} 1009 {A0} {A0} {A0} {A0}
    (OuterUR i) (OuterVR i) ({fn}.ARow i) (OuterQR i) flatEquiv
    (fun _=>rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (outerPackedTest i) j
  change (radixDigit {A0} (OuterUR i) (idxD j)*radixDigit {A0} (OuterVR i) (idxG j))%1009=IMA i j%1009 at h
  rw [outerURRead,outerVRRead] at h
  exact h
#print axioms entryNatDirectMod
end {ns}''')
 ent=pref+'OuterEntry';local=pref+'OuterLocal';fin=pref+'Outer';files={ent:''.join(q.s)}
 s=read(pref+'Local').replace('import '+pref+'Entry\n','import '+ent+'\n');assert '(entryNatDirect i j)' in s;s=s.replace('(entryNatDirect i j)\n  simpa using h','(entryNatDirectMod i j)\n  simpa using h.symm');files[local]=s
 files[fin]=read(pref).replace('import '+pref+'Local\n','import '+local+'\n')
 for nm,t in files.items():
  p=W/(nm+'.lean');assert not p.exists();p.write_text(t)
  out.append({'pair':z,'module':nm,'source_sha':hashlib.sha256(t.encode()).hexdigest(),'bytes':len(t),'input_matrix_sha':hh,'JV_source_sha':records[pref+'ProjV']['source_sha'],'FW_source_sha':records[pref+'ProjW']['source_sha'],'quotient_max':int(Q.max())})
 # Type audits of the exact modular identity and final original complex proof.
 for nm,t in [(ent,f'#check @{ns}.entryNatDirectMod\n#print axioms {ns}.entryNatDirectMod\n'),(fin,f'#check @{ns}.ComplexAugmented\n#check @{ns}.senderRadialComplex\n#check @{ns}.receiverRadialComplex\n#print axioms {ns}.ComplexAugmented\n#print axioms {ns}.senderRadialComplex\n#print axioms {ns}.receiverRadialComplex\n')]:
  p=W/(nm+'Type.lean');assert not p.exists();p.write_text('import '+nm+'\n'+t)
lf=W/('FB-PackedOuterEntries-SourceOnly-Ledger-'+''.join(f'{z:02}' for z in ids)+'.json');assert not lf.exists();lf.write_text(json.dumps(out,indent=2)+'\n');print(lf,hashlib.sha256(lf.read_bytes()).hexdigest(),sum(v['bytes'] for v in out))
