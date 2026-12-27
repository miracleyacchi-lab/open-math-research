from pathlib import Path as P
import json,hashlib,io,tarfile
p=P(__file__).resolve().parent;w=p.parent;r=w.parents[1];f=r/'finite-high-1227/fc16';u=w/'low192';q={};h=lambda x:hashlib.sha256(x).hexdigest();st=[]
def take(label,path): q[label]=path.read_bytes()
for group,mods in [('replay-main-v2',['Main']),('authenticated-elaboration-v3',['Read','TermResidual','Earlier']),('physical-bank-v7-constructor-values',['Pieces','Catalog','FourBank']),('three-real-FC-ports-v9',['Transfers'])]:
 d=f/group
 for k in mods:
  n='FC16OriginalV24'+k+'MathematicalBodyDec27';src=d/'source'/(n+'.lean');obj=d/'objects'/(n+'.olean');take(obj.name,obj);take(src.name,src);st.append(n)
  for z in (d/'logs').glob(n+'*'):take('receipt/'+n+'/'+z.name,z)
m='ActualH3AfterFiniteUpperAndFifthEntireMiddle500EntireLow192AndAllActualFourAndPairBanksDec27'
here=w/'official-after-fc-two-fifth-ports/real-all-scope-banks-and-actual-current-parent'
for d,n in [(u/'three-actual-initial-fixed-owner-bank-proofs','U5ActualOccupiedReservationsAndCompleteActualFourDonorBankDec27'),(u/'all-real-low192-direct-numerical-quota-and-4-physical-parents','U5CompleteActualFourOwnerInitialHundredAndAllLowWidth192Dec27'),(w/'long500/actual-high-port-after-entire-real-middle','U5OriginalHighScopeAfterBothGenuineWidth500MiddleRegionsDec27'),(here,m)]:
 obj=d/(n+'.olean');assert (d/'verified').read_text().startswith(h(obj.read_bytes())) and all('exit=0' in (d/(z+'.time')).read_text() for z in ['strict','audit','K'])
 for z in d.iterdir():
  if z.suffix in ['.olean','.lean']:take(z.name,z)
  elif z.is_file():take('receipt/'+n+'/'+z.name,z)
 st.append(n)
for k in ['Low28Bank','Low28Strip','Low28Wide','V24Main','V24Read','V24TermResidual','V24Earlier','V24Pieces','V24Catalog','V24FourBank','V24Transfers','V28Wide']: 
 z=w/'source38/PaperPackage38'/(k+'.lean')
 if z.is_file():take('original/'+z.name,z)
parent='ActualH3AfterTrueFourthAndFiniteCOriginalUpperOnOfficial3087Dec27'
z=f/'cold-official-FC-upper-on3087/cold-generated'/(parent+'.olean');assert h(z.read_bytes())=='b7a1b499d79d136ed3c448d8d8b5eb76323c286ed294fa5c5f3f50de3095d2fa'
take('official-parent/'+z.name,z)
src=next((f/'official-fc-upper-after-3087').rglob(parent+'.lean'));take('official-parent/'+src.name,src)
for n in ['restore.sh','README.ja.txt','pack.py']:take(n,p/n)
take('replay/timestamp_run.py',w/'timestamp_run.py')
q['stages.txt']=''.join(a+'\n' for a in st).encode()
q['SHA256SUMS']=''.join(h(b)+'  '+n+'\n' for n,b in sorted(q.items())).encode()
out=p/'H3-Official-Original-FC-Upper-Plus-Both-Fifth-High500-Low192-And-The-All-Width-Four-And-Two-Owner-Banks-Dec27.tar.xz'
with tarfile.open(out,'x:xz') as t:
 for n,v in sorted(q.items()):
  i=tarfile.TarInfo(n);i.size=len(v);i.mode=0o755 if n.endswith('.sh') else 0o644;t.addfile(i,io.BytesIO(v))
print(len(q),out.stat().st_size,h(out.read_bytes()))
