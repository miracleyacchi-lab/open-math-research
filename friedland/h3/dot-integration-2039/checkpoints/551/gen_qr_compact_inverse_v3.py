import re,pathlib
D=pathlib.Path('.'); n=112; B=2**30; p=1009; A0=C0=1024;Q0=2**17
def extract(s,name):
 m=re.search(r'def '+name+r' : Array Nat := #\[\s*(.*?)\n\]',s,re.S)
 assert m,name
 return [int(t,16) for t in re.findall(r'0x[0-9a-f]+',m.group(1))]
def digits(q,b):return [(q//b**j)%b for j in range(n)]
def pack(ds,b):return sum(x*b**j for j,x in enumerate(ds))
def arr(name,ds):return 'def '+name+' : Array Nat := #[\n'+',\n'.join('  '+hex(x) for x in ds)+'\n]\n'
def hdr(key,imports):
 return '\n'.join('import '+i for i in imports)+f'\nopen Matrix\nopen scoped BigOperators\nnamespace RectangularH3.FAOriginalQR2039.FixedKey{key}Packed\nopen RectangularH3.FBOriginalV24\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 32000000\n'
def tail(key):return f'end RectangularH3.FAOriginalQR2039.FixedKey{key}Packed\n'
def save(key,label,src,names):
 m=f'QRFixedKey{key}CompactInverse{label}V3_2039';p=D/(m+'.lean');assert not p.exists(),m;p.write_text(src+tail(key))
 (D/(m+'Type.lean')).write_text(f'import {m}\nopen RectangularH3.FAOriginalQR2039.FixedKey{key}Packed\n'+''.join('#check @'+nm+'\n#print axioms '+nm+'\n' for nm in names))
 return m
def join(name,part,kind,size=16):
 # all chunk definitions return a proposition indexed by original i.
 if kind=='C': tp='IMPC i = spreadDigits 1024 1073741824 112 (IMCRow i)'
 elif kind=='Q': tp='IMPQ i = spreadDigits 131072 1073741824 112 (IMQRow i)'
 else: tp='packedRowDot 1024 112 (MnatData[i.val]!) IMPC = 1009*IMPQ i+1073741824^i.val'
 s=f'theorem {name} : ∀ i : Fin 112, {tp} := by\n  intro i\n'
 indent='  '
 for off in range(0,n,size):
  count=min(size,n-off)
  if off+count<n:
   s+=indent+f'by_cases hi{off} : i.val < {off+count}\n'+indent+'· '
  else:s+=indent
  s+=f'let t : Fin {count} := ⟨i.val-{off},by omega⟩\n'
  ind=indent+('  ' if off+count<n else '')
  s+=ind+f'have eq : (⟨t.val+{off},by omega⟩ : Fin 112)=i := by\n'+ind+'  apply Fin.ext\n'+ind+'  dsimp [t]\n'+ind+'  omega\n'+ind+f'have h := {part}{off} t\n'+ind+'rw [eq] at h\n'+ind+'exact h\n'
  if off+count<n:s+=indent+'·\n';indent+='  '
 return s
for key in (14,15):
 old=(D/f'QRFixedKey{key}PackedInverseV2_2039.lean').read_text()
 pc=extract(old,'IMPCData');pd=extract(old,'IMPDData');a=extract(old,'IMAData')
 a2=extract((D/f'QRFixedKey{key}PackedRawV1_2039.lean').read_text(),'MnatData');assert a==a2 and len(pc)==len(pd)==len(a)==n
 # Re-encode old frozen data only, no elimination or rank search.
 cr=[];qr=[]
 for i,(c,d) in enumerate(zip(pc,pd)):
  cd=digits(c,B); dd=digits(d,B)
  assert max(cd)<C0 and pack(cd,B)==c and pack(dd,B)==d
  qd=[(v-int(i==j))//p for j,v in enumerate(dd)]
  assert min(qd)>=0 and max(qd)<Q0 and all(p*q+int(i==j)==v for j,(q,v) in enumerate(zip(qd,dd)))
  cr.append(pack(cd,C0));qr.append(pack(qd,Q0))
 rawimp=f'QRFixedKey{key}PackedRawV1_2039'
 src=hdr(key,[rawimp,'FBPackedInverseRowsV2'])+arr('IMPCData',pc)+arr('IMPDData',pd)+arr('IMCRowData',cr)+arr('IMQRowData',qr)
 src+='''def IMPC (i : Fin 112) : Nat := IMPCData[i.val]!
def IMPD (i : Fin 112) : Nat := IMPDData[i.val]!
def IMCRow (i : Fin 112) : Nat := IMCRowData[i.val]!
def IMQRow (i : Fin 112) : Nat := IMQRowData[i.val]!
def IMPQ (i : Fin 112) : Nat := (IMPD i-1073741824^i.val)/1009
def IMInv : Matrix (Fin 112) (Fin 112) K :=
  natZMatrix 1009 (fun i j => radixDigit 1024 (IMCRow i) j)
'''
 raw=save(key,'Raw',src,['IMPC','IMPD','IMCRow','IMQRow','IMPQ','IMInv'])
 # Two distinct modules for row exact spread, each no entry-by-entry checks.
 spread=[]
 for kind in ('C','Q'):
  part='IM'+kind+'SpreadPart'
  src=hdr(key,[raw]); names=[]
  for off in range(0,n,16):
   count=min(16,n-off);i=f'(⟨i.val+{off}, by omega⟩ : Fin 112)'
   tp=f'IMPC {i}=spreadDigits 1024 1073741824 112 (IMCRow {i})' if kind=='C' else f'IMPQ {i}=spreadDigits 131072 1073741824 112 (IMQRow {i})'
   name=part+str(off);src+=f'theorem {name} : ∀ i : Fin {count}, {tp} := by decide +kernel\n'
  name='IM'+kind+'Spread';src+=join(name,part,kind);src+=f'#print axioms {name}\n';spread.append(save(key,kind+'Spread',src,[name]))
 # Four unique modules per key, each 28/32 dot rows, split into 8-row decisions.
 ts=[];part='IMdotPart'
 for start in range(0,n,32):
  src=hdr(key,[raw]);names=[]
  for off in range(start,min(n,start+32),8):
   i=f'(⟨i.val+{off}, by omega⟩ : Fin 112)';count=min(8,n-off);name=part+str(off)
   src+=f'theorem {name} : ∀ i : Fin {count}, packedRowDot 1024 112 (MnatData[{i}.val]!) IMPC=1009*IMPQ {i}+1073741824^{i}.val := by decide +kernel\n'
   names.append(name);src+=f'#print axioms {name}\n'
  ts.append(save(key,'Dot'+str(start),src,names))
 src=hdr(key,spread+ts)
 src+=join('IMtest',part,'D',8)
 src+='''theorem inverseOriginal : natZMatrix 1009 Mnat * IMInv = 1 :=
  compact_fixed_inverse_rows (p:=1009) 1073741824 1024 1024 131072
    (fun i => MnatData[i.val]!) IMCRow IMQRow IMPC IMPQ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) IMCSpread IMQSpread IMtest
#print axioms inverseOriginal
'''
 save(key,'Final',src,['inverseOriginal'])
 print(key,'raw inverse and exact quotient reencoded; no rank search',raw,spread,ts)
