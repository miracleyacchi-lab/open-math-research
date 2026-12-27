"""Physical owner only. Never run Lean, mutate the FIFO, add a numerical
input, or rerun any prior certificate. For an UNISSUED new owner, pack the
same seven source bodies into one module iff the first split owner's actual
ordinary, named axiom and independent K costs leave safe headroom.
The split path remains untouched and is used when the pilot is not suitable."""
from pathlib import Path as P
import sys,re,hashlib,json
D=P(__file__).resolve().parent;p=D.parent;q=p/'selected';H=lambda b:hashlib.sha256(b).hexdigest()
def family(i):return ([f'U2Actual696Owner{i}OnlyIts286GenuinePolarEntriesAndItsOriginal67RowReductionIntoTheOneSharedNativeBasisDec27']+
 [f'U2ActualSparse696OriginalOwner{i}Native286AndRow03PairedRecord{st}Through{min(st+13,66)}Dec27'for st in range(0,67,14)]+
 [f'U2TheActualBeforechosen696Owner{i}ConsumesItsGenuineGlobalAndTwoPolarEquationsWithItsStoredOriginal02And03UntilOnlyItsSevenIdenticalOriginalCoordinatesRemainDec27'])
def mapping():
 m=json.loads((D/'compact-owner-physical-source-replacement-map.json').read_bytes())['currentUnissuedVariants']
 e=D/'compact-696-future-native-family-module-variants.json'
 if e.exists():m.update(json.loads(e.read_bytes()))
 return m
def pilot():
 m=mapping();elapsed={'strict':0.,'audit':0.,'K':0.};total=0
 for original in family(0):
  n=m.get(original,original);d=p/'future-ordinary-units'/n;obj=q/(n+'.olean')
  if not obj.is_file():return None
  for st in elapsed:
   f=d/(st+'.time')
   if not f.is_file():return None
   mt=re.fullmatch(r'wall=([0-9.]+) exit=0',f.read_text().strip())
   if not mt:return None
   elapsed[st]+=float(mt[1])
  total+=obj.stat().st_size
 return dict(stageElapsed=elapsed,rawTotal=total,isSafe=max(elapsed.values())<85 and total<3500000)
def layout(i):
 members=family(i);M=mapping();iargs=[];body=[];hashes={};terms=[]
 for n in members:
  sf=q/(n+'.lean');src=sf.read_text();hashes[n]=H(src.encode())
  m=re.findall(r'^theorem (\w+)',src,re.M);assert m and not(set(m)&set(terms));terms+=m
  for mod in re.findall(r'^import ([\w.]+)\n',src,re.M):
   if mod in members:continue
   mod=M.get(mod,mod)
   if mod not in iargs:iargs.append(mod)
  body.append('-- Verbatim original body (only imports hoisted): '+n+'\n'+re.sub(r'^import [\w.]+\n','',src,flags=re.M))
 out='U2GenuineOriginalNative696Owner'+str(i)+'OnlyOneTableOneSparsePolarAndItsFiveOriginalRowReceiptsAtTheSameMarkedPointTogetherAfterTheVerifiedSplitPilotDec27'
 b=(''.join('import '+v+'\n' for v in iargs)+'\n'+'\n'.join(body)).encode()
 assert re.findall(rb'^theorem (\w+)',b,re.M)==[x.encode()for x in terms]
 meta=dict(family=i,sourceH=H(b),sourceSize=len(b),members=hashes,imports=iargs,terms=terms,actualOriginalProductCount=2,pivotRows=67,physicalPolarPositions=286,sourceOnly=True)
 return out,b,meta
def emit(i):
 a=pilot()
 if i<1 or not a or not a['isSafe']:return None
 n,b,l=layout(i)
 if len(b)>=250000:return None
 prev=family(i);listed={x['name']for x in json.loads((D/'original696-one-lane-heavy-queue.json').read_bytes())}
 for k in prev:
  for name in {k,mapping().get(k,k)}:
   assert name not in listed and not(q/(name+'.olean')).exists()and not(p/'future-ordinary-units'/name/'source-inputs.json').exists(),('do not repack a prior or issued case',name)
 dest=q/(n+'.lean')
 if dest.exists():assert dest.read_bytes()==b
 else:dest.write_bytes(b)
 return n,l
if __name__=='__main__':
 if sys.argv[1:]==['--pilot-layout']:
  n,b,l=layout(0);print(json.dumps(dict(l,pilotStageStatus=pilot(),policy='in-memory layout only, owner0 must remain split and is never recompiled',proposedFutureModule=n),indent=2))
 else:print(json.dumps(emit(int(sys.argv[1]))))
