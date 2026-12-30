import pathlib,json,hashlib,numpy as np
D=pathlib.Path('.').resolve();R=D.parent/'h3-dot-fa-window'/'qr-fixed-minimal-v3'
p=1009;B=2**30;A0=1024;C0=1024;Q0=2**17
def pack(xs,b):return sum(int(v)*b**j for j,v in enumerate(xs))
def arr(name,rows):return 'def '+name+'Data : Array Nat := #[\n'+',\n'.join('  '+hex(int(x)) for x in rows)+'\n]\n'
for key in (3,9):
 raw=R/f'key{key:02d}.npz';z=np.load(raw);meta=json.loads((R/f'key{key:02d}.json').read_text());assert hashlib.sha256(raw.read_bytes()).hexdigest()==meta['npz_sha256']
 for k in z.files:assert hashlib.sha256(z[k].astype('<i8').tobytes()).hexdigest()==meta['array_sha256'][k]
 M,C=z['M'],z['Minv'];n=M.shape[0];assert M.shape==C.shape==(n,n)
 # Exact old projected matrix/inverse values preserved. Only fixed row products and radix quotient encoding,
 # never elimination, seed search, inverse calculation or rank estimation.
 ar=[pack(r,A0) for r in M];cr=[pack(r,C0) for r in C];pc=[pack(r,B) for r in C]
 pd=[sum(int(M[i,j])*pc[j] for j in range(n)) for i in range(n)]
 qr=[]; pq=[]
 for i,d in enumerate(pd):
  ds=[d//B**j%B for j in range(n)];assert pack(ds,B)==d
  qs=[(v-int(i==j))//p for j,v in enumerate(ds)];assert min(qs)>=0 and max(qs)<Q0 and all(p*q+int(i==j)==v for j,(q,v) in enumerate(zip(qs,ds)))
  qr.append(pack(qs,Q0));pq.append(pack(qs,B))
 ns=f'RectangularH3.FAOriginalQR2039.FixedKey{key:02d}';base=f'QRFixedKey{key:02d}OriginalPhysicalBaseV{5 if key==3 else 4}_2039'
 def hdr(imps):return '\n'.join('import '+x for x in imps)+f'\nnamespace {ns}\nopen Matrix RectangularH3.FBOriginalV24\nopen scoped BigOperators\nnoncomputable section\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 32000000\n'
 def save(label,src,names):
  name=f'QRFixedKey{key:02d}MediumInverse{label}V1_2039';f=D/(name+'.lean');assert not f.exists();f.write_text(src+''.join('#print axioms '+x+'\n' for x in names)+f'end\nend {ns}\n')
  (D/(name+'Type.lean')).write_text(f'import {name}\nopen {ns}\n'+''.join(f'#check @{x}\n#print axioms {x}\n' for x in names))
  return name
 src=hdr([base,'FBPackedInverseRowsV2'])
 for nm,rows in [('ARow',ar),('CRow',cr),('QRow',qr),('PCrow',pc),('PQrow',pq)]:src+=arr(nm,rows)+f'def {nm} (i:Fin {n}):Nat:={nm}Data[i.val]!\n'
 src+=f'''def Mmed (i j:Fin {n}):Nat:=radixDigit 1024 (ARow i) j
def Imed (i j:Fin {n}):Nat:=radixDigit 1024 (CRow i) j
'''
 rawmod=save('Raw',src,['Mmed','Imed','PCrow','PQrow'])
 src=hdr([rawmod])+f'''theorem medCR : ∀i:Fin {n}, PCrow i=spreadDigits 1024 {B} {n} (CRow i) := by decide +kernel
theorem medQR : ∀i:Fin {n}, PQrow i=spreadDigits 131072 {B} {n} (QRow i) := by decide +kernel
theorem medTest : ∀i:Fin {n}, packedRowDot 1024 {n} (ARow i) PCrow=1009*PQrow i+{B}^i.val := by decide +kernel
theorem medInv : natZMatrix 1009 Mmed*natZMatrix 1009 Imed=1 :=
  compact_fixed_inverse_rows (p:=1009) {B} 1024 1024 131072 ARow CRow QRow PCrow PQrow
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) medCR medQR medTest
'''
 prod=save('Product',src,['medInv'])
 src=hdr([prod])+f'''theorem medMRead:∀i j:Fin {n},(Mmed i j:K)=M i j:=by intro i;fin_cases i <;> decide +kernel
theorem medIRead:∀i j:Fin {n},(Imed i j:K)=Minv i j:=by intro i;fin_cases i <;> decide +kernel
theorem cinv:M*Minv=1:=by
  have hM : natZMatrix 1009 Mmed=M:=by ext i j; exact medMRead i j
  have hI : natZMatrix 1009 Imed=Minv:=by ext i j; exact medIRead i j
  rw [←hM,←hI]
  exact medInv
'''
 final=save('Final',src,['cinv'])
 m=f'QRFixedKey{key:02d}SplitFinalV8_2039';nn=f'QRFixedKey{key:02d}SplitFinalV9_2039'
 s=(D/(m+'.lean')).read_text().replace(f'QRFixedKey{key:02d}SplitInverseV7_2039',final)
 (D/(nn+'.lean')).write_text(s);(D/(nn+'Type.lean')).write_text((D/(m+'Type.lean')).read_text().replace(m,nn))
 print(key,'source only exact old inverse row products',rawmod,prod,final)
