#!/usr/bin/env python3
"""Deterministic COMBINATORIAL slot assignment from the independently
reviewed V24-MARKED-SAMEBLOCK-TRUE-GROUP-COMMON-OPEN.md. No matrix
rank, search, minor selection, inverse or field computation. Produces
literal group/slot metadata and decidable proof conditions only.
"""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
note=W/'V24-MARKED-SAMEBLOCK-TRUE-GROUP-COMMON-OPEN.md'
assert hashlib.sha256(note.read_bytes()).hexdigest()=='c0e476217510a44baeb7a2bf07a1f401785636480ff0ea95083acc943d6795db'
def arr(a):
 if isinstance(a,list): return '#['+','.join(arr(b) for b in a)+']'
 return str(a).lower() if isinstance(a,bool) else str(a)
records=[]
for a,sizes in [(25,[[4,5,5,5,5],[4,5,5,5,5],[5,6,6,6]]),(27,[[5,5,5,5,6]]*3)]:
 group=[];color=[];labels=[];base=[]
 for c,cs in enumerate(sizes,1):
  for m in cs:
   g=len(labels);ls=list(range(len(group),len(group)+m))
   labels.append(ls);color.append(c);base.append(ls[-1]);group.extend([g]*m)
 n=len(group);d=len(labels)
 nonbase=[l for l in range(n) if l!=base[group[l]]]
 freeByColor=[[l for l in nonbase if color[group[l]]==c] for c in (1,2,3)]
 assert all(len(x)==a-6 for x in freeByColor)
 freeLabel=[[freeByColor[c][t] for c in range(3)] for t in range(a-6)]
 freeOf=[[0,0] for _ in range(n)]
 for t,ls in enumerate(freeLabel):
  for c,l in enumerate(ls): freeOf[l]=[t,c]
 alpha=[];slot=[];hi=[];good=[];donor=[];third=[]
 names=('targetLabel','ownLabel','donorLabel','badZeroLabel','badOneLabel','thirdLabel')
 witness={x:[] for x in names}
 for g in range(d):
  c=color[g];c1=c%3+1;c2=c1%3+1;donor.append(c1);third.append(c2)
  m=len(labels[g]);H={0,*range(6,6+m-1)};tails=list(range(6+m-1,a))
  h=length=sum(1 for u in range(d) if color[u]==c)-1
  Mgood=list(range(1,h+1));Mbad=list(range(h+1,6))
  G=set(tails+Mgood);outside=set(range(a))-H
  assert set(tails+Mgood+Mbad)==outside and len(Mbad) in (1,2)
  hs=[i in H for i in range(a)];gs=[i in G for i in range(a)]
  al=[False]*d;sl=[a]*n
  def assign(l,i):
   assert sl[l]==a and 0<=i<a
   assert l!=base[group[l]] or i<6
   sl[l]=i
  for l,i in zip(labels[g][:-1],range(6,6+m-1)):assign(l,i)
  assign(base[g],0)
  own=[u for u in range(d) if color[u]==c and u!=g]
  for u in own:al[u]=True
  fs=[l for u in own for l in labels[u][:-1]]
  assert len(fs)==len(tails) and len(own)==len(Mgood)
  for l,i in zip(fs,tails):assign(l,i)
  for u,i in zip(own,Mgood):assign(base[u],i)
  dg=[u for u in range(d) if color[u]==c1];plus=dg[0];al[plus]=True
  for l,i in zip([base[plus]]+labels[plus][:-1],Mbad):assign(l,i)
  for u,i in zip(dg[1:],Mbad):assign(base[u],i)
  fs=[l for u in dg for l in labels[u][:-1] if sl[l]==a];assert len(fs)>=len(tails)
  for l,i in zip(fs,tails):assign(l,i)
  rem=[l for u in dg for l in labels[u] if sl[l]==a];assert len(rem)>=len(Mgood)
  for l,i in zip(rem,Mgood):assign(l,i)
  tg=[u for u in range(d) if color[u]==c2]
  fs=[l for u in tg for l in labels[u][:-1]];assert len(fs)>=len(tails)
  for l,i in zip(fs,tails):assign(l,i)
  rem=[l for u in tg for l in labels[u] if sl[l]==a];assert len(rem)>=5
  for l,i in zip(rem,range(1,6)):assign(l,i)
  # Explicit lookup from the deterministic assignment. This is a slot
  # readback, not a search for a rank or a new factor sample.
  # Preindex every assigned slot by the properties used in the proof.
  look={}
  for l,i in enumerate(sl):
   if i==a: continue
   u=group[l];look.setdefault(('group',u,i),l)
   look.setdefault(('color',color[u],i),l)
   look.setdefault(('alpha',color[u],al[u],i),l)
  entries={x:[0]*a for x in names}
  for i in range(a):
   if i in H: entries['targetLabel'][i]=look['group',g,i]
   elif i in G:
    entries['ownLabel'][i]=look['alpha',c,True,i]
    entries['donorLabel'][i]=look['color',c1,i]
   else:
    entries['badZeroLabel'][i]=look['alpha',c1,False,i]
    entries['badOneLabel'][i]=look['alpha',c1,True,i]
   if i not in H: entries['thirdLabel'][i]=look['alpha',c2,False,i]
  assert not al[g] and all(sl[base[u]]==a or sl[base[u]]<6 for u in range(d))
  alpha.append(al);slot.append(sl);hi.append(hs);good.append(gs)
  for name in names:witness[name].append(entries[name])
 # Raw exact source arrays, no numeric rank whatsoever.
 data={'group':group,'base':base,'color':color,'donor':donor,'third':third,
       'freeLabel':freeLabel,'freeOf':freeOf,'alpha':alpha,'slot':slot,'inH':hi,'good':good,**witness}
 ns=f'SM{a}';mod=f'FBSameMarked{a}Layout2039'
 out='import FBSameMarkedLayout2039\nopen scoped BigOperators\nnamespace RectangularH3.FBOriginalV24.'+ns+'\n\n'
 for name,v in data.items():
  typ='Bool' if name in ('alpha','inH','good') else 'Nat'
  typ='Array '+typ if len(v)>0 and isinstance(v[0],list) else typ
  out+=f'def {name}Data : Array ({typ}) := {arr(v)}\n'
 out+='\n'
 typmap={'group':(f'Fin {n}',f'Fin {d}',d),'base':(f'Fin {d}',f'Fin {n}',n),
         **{x:(f'Fin {d}','Fin 4',4) for x in ('color','donor','third')}}
 for name,(tot,res,lim) in typmap.items():
  out+=f'def {name} (i:{tot}):{res}:=⟨{name}Data[i.val]!%{lim},Nat.mod_lt _ (by decide)⟩\n'
 out+=f'''def freeLabel (u:SMFree {a}):Fin {n}:=⟨(freeLabelData[u.1.val]!)[u.2.val]!%{n},Nat.mod_lt _ (by decide)⟩
def freeOf (l:Fin {n}):SMFree {a}:=
  (⟨(freeOfData[l.val]!)[0]!%{a-6},Nat.mod_lt _ (by decide)⟩,
   ⟨(freeOfData[l.val]!)[1]!%3,Nat.mod_lt _ (by decide)⟩)
def alpha (g h:Fin {d}):Bool:=(alphaData[g.val]!)[h.val]!
def slot (g:Fin {d}) (l:Fin {n}):Option (Fin {a}):=
  let z:=(slotData[g.val]!)[l.val]!
  if h:z<{a} then some ⟨z,h⟩ else none
def inH (g:Fin {d}) (i:Fin {a}):Bool:=(inHData[g.val]!)[i.val]!
def good (g:Fin {d}) (i:Fin {a}):Bool:=(goodData[g.val]!)[i.val]!
'''
 for name in names:
  out+=f'def {name} (g:Fin {d}) (i:Fin {a}):Fin {n}:=⟨({name}Data[g.val]!)[i.val]!%{n},Nat.mod_lt _ (by decide)⟩\n'
 # Separate exact finite proof declarations, never a rank/computed matrix.
 props={
  'base_group':f'∀ g:Fin {d},group (base g)=g',
  'color_ne_zero':f'∀ g:Fin {d},color g≠0',
  'donor_ne_zero':f'∀ g:Fin {d},donor g≠0',
  'third_ne_zero':f'∀ g:Fin {d},third g≠0',
  'colors_cover':f'∀ (g:Fin {d}) (b:Fin 4),b=0∨b=color g∨b=donor g∨b=third g',
  'free_nonbase':f'∀ u:SMFree {a},freeLabel u≠base (group (freeLabel u))',
  'free_color':f'∀ u:SMFree {a},(color (group (freeLabel u))).val=u.2.val+1',
  'free_left':f'∀ u:SMFree {a},freeOf (freeLabel u)=u',
  'free_right':f'∀ l:Fin {n},l≠base (group l)→freeLabel (freeOf l)=l',
  # Direct slot base safety: test Option match rather than search over all i.
  'base_slot_marked':f'∀ (g h:Fin {d}) (i:Fin {a}),slot g (base h)=some i→i.val<6',
  'target_alpha':f'∀ g:Fin {d},alpha g g=false',
  'target_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=true→group (targetLabel g i)=g ∧ slot g (targetLabel g i)=some i',
  'own_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=false→good g i=true→color (group (ownLabel g i))=color g ∧ alpha g (group (ownLabel g i))=true ∧ slot g (ownLabel g i)=some i',
  'donor_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=false→good g i=true→color (group (donorLabel g i))=donor g ∧ slot g (donorLabel g i)=some i',
  'bad_zero_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=false→good g i=false→color (group (badZeroLabel g i))=donor g ∧ alpha g (group (badZeroLabel g i))=false ∧ slot g (badZeroLabel g i)=some i',
  'bad_one_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=false→good g i=false→color (group (badOneLabel g i))=donor g ∧ alpha g (group (badOneLabel g i))=true ∧ slot g (badOneLabel g i)=some i',
  'third_read':f'∀ (g:Fin {d}) (i:Fin {a}),inH g i=false→color (group (thirdLabel g i))=third g ∧ alpha g (group (thirdLabel g i))=false ∧ slot g (thirdLabel g i)=some i'}
 for name,prop in props.items():
  out+=f'theorem {name} : {prop}:=by\n  decide +kernel\n'
 out+=f'\ndef exactLayout : SameMarkedLayout {a} {n} {d} where\n  six_le:=by decide\n'
 for name in ['group','base','color','donor','third','freeLabel','freeOf','alpha','slot','inH','good',*names,*props]:
  out+=f'  {name}:={name}\n'
 out+='\n#print axioms exactLayout\nend RectangularH3.FBOriginalV24.'+ns+'\n'
 p=W/(mod+'.lean');assert not p.exists();p.write_text(out)
 q=W/(mod+'Type.lean');assert not q.exists();q.write_text('import '+mod+'\n'+'#check RectangularH3.FBOriginalV24.'+ns+'.exactLayout\n#print axioms RectangularH3.FBOriginalV24.'+ns+'.exactLayout\n')
 records.append({'module':mod,'a':a,'n':n,'d':d,'metadata':data,'source_sha':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size})
p=W/'FB-SameMarked-DeterministicSlotMetadata-SourceOnly.json';assert not p.exists();p.write_text(json.dumps({'status':'SOURCE ONLY; deterministic allocation from reviewed structural proof; no numerical rank/matrix test','proof_note_sha':hashlib.sha256(note.read_bytes()).hexdigest(),'cases':records},indent=2)+'\n')
print(p.name,hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_size)
for x in records:print(x['module'],x['source_sha'],x['bytes'])
