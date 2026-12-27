from pathlib import Path as P
import json,re,sys
p=P(__file__).resolve().parent;s=p/'selected';q=p/'actual-clipped-14319';revision=sys.argv[1];assert re.fullmatch(r'Correction\d+',revision)
repl={}
a=next(s.glob('U2TheActualUnroundedTwelveOverComplexNumbers*ReusedFusedPhysicalParentsR5.lean'))
def put(f,v):
 if f.exists():assert v==f.read_text(),f
 else:f.write_text(v)
new=a.with_name(a.stem+'ExactDetMapR6.lean');txt=a.read_text().replace('change (B.map f).det=0;rw [←RingHom.map_det,z,map_zero]', 'change (B.map f).det=0;exact (f.map_det B).symm.trans (by rw[z,map_zero])').replace('Module.finrank_pi,Fintype.card_fin,finrank_top','Module.finrank_pi,Fintype.card_fin');put(new,txt);repl[a.stem]=new.stem
h=next(s.glob('U2EveryActualLocalUnroundedSenderAndReceiverPlaneFromOneOriginalSmallOwnerPivot*Dec27.lean'));repl[h.stem]=h.stem+'R2'
a=next(s.glob('U2TheTrueNoPrivatePaper661Branch*WithSameRealR3AdditionalRowsDec27.lean'));repl[a.stem]=a.stem+'ExplicitMatrixR4'
todo=[next(s.glob('U2TheActualSmallFourteenFiftyfiveChartCombines*Dec27.lean')),next(s.glob('U2TheSameActualFourteenFiftyFiveLocalThreeDimensionalSenders*Dec27.lean'))]
extra=p/'reviewed-exact-replacements-native-p0-after-real-frontend.json'
if extra.exists():repl.update(json.loads(extra.read_text()))
newly=[]
def visit(f):
 if f.stem in repl:return repl[f.stem]
 st=f.read_text();aft=st
 for m in re.findall(r'^import ([\w.]+)',st,re.M):
  src=next((d/(m+'.lean')for d in [s,q]if (d/(m+'.lean')).is_file()),None)
  if src is None:continue
  if src.with_suffix('.olean').is_file():continue
  revised=visit(src)
  if m!=revised:aft=aft.replace('import '+m+'\n','import '+revised+'\n')
 if aft!=st:
  f2=f.with_name(f.stem+revision+'.lean');put(f2,aft);repl[f.stem]=f2.stem;newly.append(f2.stem);return f2.stem
 return f.stem
roots=[visit(f)for f in todo];(p/('p0-original-corrected-roots-'+revision+'.json')).write_text(json.dumps({'roots':roots,'sources':repl},indent=2)+'\n')
print('distinct compiled-diagnostic revisions',len(repl),'dependent thin updates',len(newly))
