from pathlib import Path as P
import json,hashlib
d=P(__file__).resolve().parent;p=d.parent;s=p/'selected';cfg=d/'original696-one-lane-heavy-queue.json';old=cfg.read_bytes();items=json.loads(old)
def save(f,v):
 if f.exists():assert f.read_bytes()==v,f
 else:f.write_bytes(v)
def one(pat):return next(x for x in s.glob(pat+'Exact770R3.lean') if not x.name.endswith('.audit.lean'))
def new(n):return n.removesuffix('ExactFinCastR2Exact770R3')+'LiteralSplit770R4'
gl=['U2EveryAnnihilatorOfThe696*','U2TheSeventyFourGenuineOwnerPolarMaps*','U2TheSevenOriginalGaleEquations*']
mods=[(one(a).stem,new(one(a).stem)) for a in gl];rest=list(mods)
for a,b in mods:
 src=(s/(a+'.lean')).read_text()
 if a==mods[0][0]:
  prev='   · have x: (digit696 originalCells (148+t.val)%770)%14≠i.val:=fun h=>e (Fin.ext (h.symm.trans v.symm))\n     simp [headX,sparseX,actualMarkForUnitCell,pos,sub,x,e]'
  assert prev in src
  src=src.replace(prev,prev.split('\n')[0]+'\n     have nx:digit696 originalCells (148+t.val)%14≠i.val:=by simpa using x\n     simp [headX,sparseX,actualMarkForUnitCell,pos,sub,nx,e]')
  prev=' simpa only [T,originalSparseEval696,mul_assoc,dl,Finset.sum_const_zero,add_zero] using split'
  assert prev in src
  src=src.replace(prev,' have il(q:Fin 148):T (s (.inl q))=headY (mark h) (livePair q).1*(headX (mark h) (livePair q).2*F (livePair q).1 (livePair q).2):=rfl\n simp only [il,dl,Finset.sum_const_zero,add_zero] at split\n simpa only [originalSparseEval696,mul_assoc] using split')
 for x,y in mods:src=src.replace('import '+x+'\n','import '+y+'\n')
 save(s/(b+'.lean'),src.encode())
# Migrate all downstream *unissued* warm imports transitively, leave old source immutable.
for t in sorted(items,key=lambda t:t['priority']):
 if t['action']!='warm' or t['name']in dict(rest):continue
 f=s/(t['name']+'.lean')
 if not f.exists():continue
 src=f.read_text();upd=src
 for x,y in rest:upd=upd.replace('import '+x+'\n','import '+y+'\n')
 if upd!=src:
  a=f.stem;b=a+'SplitR4'
  save(s/(b+'.lean'),upd.encode());rest.append((a,b))
pairs=dict(rest)
for t in items:
 t['name']=pairs.get(t['name'],t['name']);t['requires']=[pairs.get(x,x)for x in t['requires']]
name=next((p/'remote-cold').glob('H3-U2-Independent-K-Verified-Genuine-Original-All-Three-Receiver-Quotients-and-Four-Before-Images*')).name
if not any(t['name']==name for t in items):items.append(dict(priority=14.2,action='cold',name=name,requires=[]))
h=hashlib.sha256(old).hexdigest();save(d/'immutable-queue-snapshots'/(h+'.json'),old)
tmp=cfg.with_suffix('.next');tmp.write_text(json.dumps(items,indent=2)+'\n');tmp.replace(cfg);print(*rest,sep='\n')
