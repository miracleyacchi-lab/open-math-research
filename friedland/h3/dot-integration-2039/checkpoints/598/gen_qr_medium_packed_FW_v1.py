import pathlib,json,hashlib,numpy as np
D=pathlib.Path('.').resolve();R=D.parent/'h3-dot-fa-window'/'qr-fixed-minimal-v3'
p=1009;B=2**40
def pack(a,b):return sum(int(v)*b**j for j,v in enumerate(a))
def array(name,rows):return f'def {name}Data : Array Nat := #[\n'+',\n'.join('  '+hex(int(x)) for x in rows)+'\n]\n'
def rowjoin(name,part,n,expr,size=8):
 s=f'theorem {name} (i:Fin {n}): {expr("i")} := by\n';ind='  '
 for off in range(0,n,size):
  k=min(size,n-off)
  if off+k<n:s+=ind+f'by_cases hi{off}:i.val<{off+k}\n'+ind+'· '
  else:s+=ind
  s+=f'let t:Fin {k}:=⟨i.val-{off},by omega⟩\n';inn=ind+('  ' if off+k<n else '')
  s+=inn+f'have eq:(⟨t.val+{off},by omega⟩:Fin {n})=i := by\n'+inn+'  apply Fin.ext\n'+inn+'  dsimp [t]\n'
  if off:s+=inn+'  omega\n'
  s+=inn+f'have h:={part}{off} t\n'+inn+'rw [eq] at h\n'+inn+'exact h\n'
  if off+k<n:s+=ind+'·\n';ind+='  '
 return s
for key in (3,9):
 raw=R/f'key{key:02d}.npz';z=np.load(raw);meta=json.loads((R/f'key{key:02d}.json').read_text());assert hashlib.sha256(raw.read_bytes()).hexdigest()==meta['npz_sha256']
 for k in z.files:assert hashlib.sha256(z[k].astype('<i8').tobytes()).hexdigest()==meta['array_sha256'][k]
 F,W,FW=z['F'],z['W'],z['FW'];G,D0=F.shape;D1,H=W.shape;assert D0==D1 and FW.shape==(G,H)
 ns=f'RectangularH3.FAOriginalQR2039.FixedKey{key:02d}';base=f'QRFixedKey{key:02d}OriginalPhysicalBaseV{5 if key==3 else 4}_2039'
 def hdr(imports):return '\n'.join('import '+x for x in imports)+f'\nnamespace {ns}\nopen Matrix RectangularH3.FBOriginalV24\nopen scoped BigOperators\nnoncomputable section\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 32000000\n'
 def save(label,src,names):
  n=f'QRFixedKey{key:02d}MediumPacked{label}V1_2039';f=D/(n+'.lean');assert not f.exists();f.write_text(src+''.join(f'#print axioms {x}\n' for x in names)+f'end\nend {ns}\n')
  (D/(n+'Type.lean')).write_text(f'import {n}\nopen {ns}\n'+''.join(f'#check @{x}\n#print axioms {x}\n' for x in names))
  return n
 # Old frozen rows; derive exact unmodded packed dot result certificates only, no rank.
 PC=[pack(row,B) for row in W]
 PD=[sum(int(F[i,j])*PC[j] for j in range(D0)) for i in range(G)]
 for i in range(G):
  for h in range(H):assert (PD[i]//B**h%B)%p==int(FW[i,h])
 src=hdr([base,'QRFastPackedReadsV1_2039','QRPhysicalIntegerDecidableV1_2039'])
 for name,mat,bb in [('Fmed',F,1024),('Wmed',W,1024),('FWmed',FW,1024)]:src+=array(name,[pack(row,bb) for row in mat])
 src+=array('FWpc',PC)+array('FWpd',PD)
 src+=f'''def Fmed (i:Fin {G}) (j:Fin {D0}):Nat:=radixDigit 1024 (FmedData[i.val]!) j
def Wmed (i:Fin {D0}) (j:Fin {H}):Nat:=radixDigit 1024 (WmedData[i.val]!) j
def FWmed (i:Fin {G}) (j:Fin {H}):Nat:=radixDigit 1024 (FWmedData[i.val]!) j
def FWpc (i:Fin {D0}):Nat:=FWpcData[i.val]!
def FWpd (i:Fin {G}):Nat:=FWpdData[i.val]!
'''
 rawmod=save('Raw',src,['Fmed','Wmed','FWmed'])
 # actual packed product and exact no carry
 src=hdr([rawmod])+f'''theorem FWpcBound:∀i:Fin {D0},FWpc i<{B}^{H}:=by decide +kernel
theorem FWpdBound:∀i:Fin {G},FWpd i<{B}^{H}:=by decide +kernel
theorem FWrightRaw:∀i:Fin {D0},spreadDigits 1024 {B} {H} (WmedData[i.val]!)=FWpc i:=by decide +kernel
theorem FWright (i:Fin {D0}) (j:Fin {H}):radixDigit {B} (FWpc i) j=Wmed i j :=
  spread_read2039 (by decide) (by decide) (FWpcBound i) (FWrightRaw i) j
theorem FWtestRaw:∀i:Fin {G},packedRowDot 1024 {D0} (FmedData[i.val]!) FWpc=FWpd i:=by decide +kernel
theorem FWtest (i:Fin {G}):(∑j:Fin {D0},Fmed i j*FWpc j)=FWpd i:=
  (packedRowDot_eq_sum 1024 {D0} (FmedData[i.val]!) FWpc).symm.trans (FWtestRaw i)
theorem FWoutRaw:∀i:Fin {G},residueSpread2039 {B} 1024 1009 {H} (FWpd i)=FWmedData[i.val]!:=by decide +kernel
theorem FWoutBound:∀i:Fin {G},FWmedData[i.val]!<1024^{H}:=by decide +kernel
theorem FWout (i:Fin {G})(j:Fin {H}):radixDigit {B} (FWpd i) j%1009=FWmed i j:=
  residue_read2039 (by decide) (by decide) (FWoutBound i) (FWoutRaw i) j
theorem FWprod (i:Fin {G})(j:Fin {H}):(∑ u:Fin {D0},Fmed i u*Wmed u j)%1009=FWmed i j:=
  packed_physical_product (p:=1009) {B} 1023 1023 Fmed Wmed FWmed FWpc FWpd
    (by decide) (by decide)
    (fun _ _=>Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1024)))
    (fun _ _=>Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1024)))
    FWright FWpcBound FWpdBound FWtest FWout i j
'''
 prod=save('Product',src,['FWprod'])
 src=hdr([rawmod])
 for off in range(0,H,8):
  h=f'(⟨i.val+{off},by omega⟩:Fin {H})';k=min(8,H-off)
  src+=f'theorem WphysPart{off}:∀(i:Fin {k})(j:Fin {D0}),(Wmed j {h}:ℤ)=qrIntegerW factors (pick {h}) j := intEqAllSound (fun i j=>(Wmed j {h}:ℤ)) (fun i j=>qrIntegerW factors (pick {h}) j) (by decide +kernel)\n'
 # rowjoin needs j binder and arguments, generate by replacing exact skeleton.
 st=rowjoin('WphysRead','WphysPart',H,lambda i:f'(Wmed j {i}:ℤ)=qrIntegerW factors (pick {i}) j')
 st=st.replace(f'(i:Fin {H}):',f'(i:Fin {H})(j:Fin {D0}):')
 import re
 st=re.sub(r'(have h:=WphysPart\d+ t)\n',r'\1 j\n',st)
 src+=st
 wread=save('PhysicalW',src,['WphysRead'])
 src=hdr([prod,wread])+f'''def FW : Matrix (Fin {G}) (Fin {H}) K := natRectMatrix 1009 FWmed
theorem FmedRead:∀(i:Fin {G})(j:Fin {D0}),(Fmed i j:K)=F i j := by
  intro i
  fin_cases i <;> decide +kernel
theorem wmedCast (h:Fin {H})(j:Fin {D0}):
    (qrIntegerW factors (pick h) j:K)=(Wmed j h:K) := by
  simpa using congrArg (fun z:ℤ=>(z:K)) (WphysRead h j).symm
theorem FWRead (i:Fin {G})(h:Fin {H}): F.mulVec (fun j=>(qrIntegerW factors (pick h) j:K)) i=FW i h:=by
  change (∑j:Fin {D0}, F i j*(qrIntegerW factors (pick h) j:K))=(FWmed i h:K)
  simp only [wmedCast,←FmedRead]
  exact (projected_nat_value Wmed (Fmed i) (FWmed i) (fun h=>(FWprod i h).symm) h).symm
'''
 final=save('FWRead',src,['FWRead'])
 for lab in ('Entries','Final'):
  old=f'QRFixedKey{key:02d}Split{lab}V7_2039';new=f'QRFixedKey{key:02d}Split{lab}V8_2039'
  s=(D/(old+'.lean')).read_text().replace(f'QRFixedKey{key:02d}SplitFWV7_2039',final).replace(f'QRFixedKey{key:02d}SplitEntriesV7_2039',f'QRFixedKey{key:02d}SplitEntriesV8_2039')
  (D/(new+'.lean')).write_text(s);(D/(new+'Type.lean')).write_text((D/(old+'Type.lean')).read_text().replace(old,new))
 print(key,'packed FW source only',prod,wread,final)
